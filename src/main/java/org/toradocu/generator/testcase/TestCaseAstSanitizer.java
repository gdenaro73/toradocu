package org.toradocu.generator.testcase;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collections;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Optional;
import java.util.Set;

import org.slf4j.Logger;
import org.slf4j.LoggerFactory;

import com.github.javaparser.StaticJavaParser;
import com.github.javaparser.ast.CompilationUnit;
import com.github.javaparser.ast.Node;
import com.github.javaparser.ast.NodeList;
import com.github.javaparser.ast.body.Parameter;
import com.github.javaparser.ast.body.VariableDeclarator;
import com.github.javaparser.ast.expr.BinaryExpr;
import com.github.javaparser.ast.expr.CastExpr;
import com.github.javaparser.ast.expr.Expression;
import com.github.javaparser.ast.expr.InstanceOfExpr;
import com.github.javaparser.ast.expr.LambdaExpr;
import com.github.javaparser.ast.expr.MethodCallExpr;
import com.github.javaparser.ast.expr.NameExpr;
import com.github.javaparser.ast.expr.VariableDeclarationExpr;
import com.github.javaparser.ast.stmt.BlockStmt;
import com.github.javaparser.ast.stmt.ExpressionStmt;
import com.github.javaparser.ast.stmt.Statement;
import com.github.javaparser.ast.type.ClassOrInterfaceType;
import com.github.javaparser.resolution.declarations.ResolvedMethodDeclaration;
import com.github.javaparser.resolution.declarations.ResolvedTypeParameterDeclaration;
import com.github.javaparser.resolution.types.ResolvedReferenceType;
import com.github.javaparser.resolution.types.ResolvedType;

/**
 * Sanitizes EvoSuite-generated test ASTs and generated oracle statements to
 * prevent compilation failures and runtime {@code ClassCastException}s caused
 * by provably distinct generic casts, contravariant calls, or heap-polluted
 * generic types.
 */
public final class TestCaseAstSanitizer {
	private static final Logger log = LoggerFactory.getLogger(TestCaseAstSanitizer.class);

	private static final Set<String> STREAM_CONTRAVARIANT_METHODS = Collections
			.unmodifiableSet(new HashSet<>(Arrays.asList("allMatch", "anyMatch", "noneMatch", "filter", "forEach",
					"forEachOrdered", "peek", "map", "mapToInt", "mapToLong", "mapToDouble", "flatMap")));

	private TestCaseAstSanitizer() {
	}

	/**
	 * Bridges parameterized casts via an intermediate {@code (Object)} cast so
	 * javac does not reject provably distinct generic casts emitted by EvoSuite
	 * (e.g., {@code (Collection<Foo>) hashSet0}).
	 */
	public static void sanitizeGenericCasts(CompilationUnit cu) {
		List<CastExpr> casts = new ArrayList<>(cu.findAll(CastExpr.class));
		Collections.reverse(casts); // bottom-up for nested casts

		for (CastExpr castExpr : casts) {
			if (!castExpr.getType().isClassOrInterfaceType()) {
				continue;
			}
			ClassOrInterfaceType targetAstType = castExpr.getType().asClassOrInterfaceType();
			if (!targetAstType.getTypeArguments().isPresent()) {
				continue;
			}

			Expression unwrappedInner = AstTypeUtils.unwrapEnclosed(castExpr.getExpression());
			if (unwrappedInner.isNullLiteralExpr() || unwrappedInner.isLambdaExpr()
					|| unwrappedInner.isMethodReferenceExpr() || AstTypeUtils.isObjectCast(unwrappedInner)) {
				continue;
			}

			castExpr.setExpression(AstTypeUtils.castToObject(castExpr.getExpression()));
		}
	}

	/**
	 * Casts the second argument of 2-arg {@code cardinality(obj, iterable)} calls
	 * inside generated oracle statements to raw {@code java.lang.Iterable},
	 * preventing contravariant {@code Iterable<? super O>} compile errors on
	 * heterogeneous or wildcard-typed collections.
	 */
	public static void sanitizeCardinalityCalls(Statement stmt) {
		List<MethodCallExpr> cardinalityCalls = stmt.findAll(MethodCallExpr.class,
				m -> "cardinality".equals(m.getNameAsString()) && m.getArguments().size() == 2);
		for (MethodCallExpr call : cardinalityCalls) {
			Expression secondArg = call.getArgument(1);
			if (AstTypeUtils.isRawIterableCast(secondArg)) {
				continue;
			}
			Expression wrapped = AstTypeUtils.parenthesizeForCast(secondArg);
			CastExpr rawIterableCast = new CastExpr(StaticJavaParser.parseType("java.lang.Iterable"), wrapped);
			call.setArgument(1, rawIterableCast);
		}
	}

	/**
	 * Explicitly types untyped single-parameter lambdas passed to contravariant
	 * reference-stream / {@code Iterable} operations as {@code (Object x) -> ...}
	 * whenever every usage of {@code x} in the body accepts {@code Object}. This
	 * prevents {@code LambdaMetafactory} from emitting runtime {@code checkcast}
	 * instructions against heap-polluted generic element types.
	 */
	public static void sanitizeOracleLambdas(Statement stmt) {
		for (LambdaExpr lambda : stmt.findAll(LambdaExpr.class)) {
			if (lambda.getParameters().size() != 1) {
				continue;
			}
			Parameter param = lambda.getParameter(0);
			if (!param.getType().isUnknownType()) {
				continue;
			}

			Optional<Node> parentOpt = AstTypeUtils.outermostEnclosed(lambda).getParentNode();

			if (!parentOpt.isPresent() || !(parentOpt.get() instanceof MethodCallExpr)) {
				continue;
			}

			MethodCallExpr enclosingCall = (MethodCallExpr) parentOpt.get();
			if (!isReferenceStreamOrIterableCall(enclosingCall)) {
				continue;
			}

			if (canWidenLambdaParamToObject(lambda, param.getNameAsString())) {
				param.setType(StaticJavaParser.parseType("Object"));
				lambda.setEnclosingParameters(true);
			}
		}
	}

	/**
	 * Bridges reference-type {@code ==} and {@code !=} comparisons inside generated
	 * oracle statements with an {@code (Object)} cast when the two operands have
	 * provably incompatible static types (e.g., {@code Predicate<Foo>} vs
	 * {@code InstanceofPredicate}), without altering primitive or unboxing
	 * comparisons.
	 */
	public static void sanitizeOracleEqualityComparisons(Statement stmt) {
		List<BinaryExpr> comparisons = new ArrayList<>(
				stmt.findAll(BinaryExpr.class, b -> b.getOperator() == BinaryExpr.Operator.EQUALS
						|| b.getOperator() == BinaryExpr.Operator.NOT_EQUALS));
		Collections.reverse(comparisons);

		for (BinaryExpr bin : comparisons) {
			Expression left = bin.getLeft();
			Expression right = bin.getRight();

			if (AstTypeUtils.isNullLiteral(left) || AstTypeUtils.isNullLiteral(right) || AstTypeUtils.isObjectCast(left)
					|| AstTypeUtils.isObjectCast(right)) {
				continue;
			}
			if (AstTypeUtils.isPrimitiveLiteral(left) || AstTypeUtils.isPrimitiveLiteral(right)) {
				continue;
			}

			ResolvedType leftType = AstTypeUtils.tryResolveType(left);
			ResolvedType rightType = AstTypeUtils.tryResolveType(right);

			if ((leftType != null && leftType.isPrimitive()) || (rightType != null && rightType.isPrimitive())) {
				continue;
			}
			if ((leftType != null && AstTypeUtils.isJavaLangObject(leftType))
					|| (rightType != null && AstTypeUtils.isJavaLangObject(rightType))) {
				continue;
			}

			if (leftType != null && rightType != null) {
				if (AstTypeUtils.isSameOrRelatedReferenceType(leftType, rightType)) {
					continue;
				}
				bin.setLeft(AstTypeUtils.castToObject(left));
			} else if (leftType != null && AstTypeUtils.isNonWrapperReferenceType(leftType)) {
				// Only non-wrapper reference types can never participate in primitive unboxing
				bin.setLeft(AstTypeUtils.castToObject(left));
			} else if (rightType != null && AstTypeUtils.isNonWrapperReferenceType(rightType)) {
				bin.setRight(AstTypeUtils.castToObject(right));
			}
		}
	}

	/**
	 * Widens local variables initialized by type-variable-returning generic method
	 * calls to {@code Object} when all subsequent usages in their block accept
	 * {@code Object}. This prevents {@code javac} from emitting a runtime
	 * {@code checkcast} against heap-polluted generic return types (e.g., when
	 * EvoSuite instantiates {@code T} with an unrelated type via bridged casts).
	 */
	public static void sanitizeGenericReturnVariables(CompilationUnit cu) {
		for (VariableDeclarationExpr vde : cu.findAll(VariableDeclarationExpr.class)) {
			if (vde.getVariables().size() != 1) {
				continue;
			}
			if (!vde.getParentNode().isPresent() || !(vde.getParentNode().get() instanceof ExpressionStmt)) {
				continue;
			}
			ExpressionStmt declStmt = (ExpressionStmt) vde.getParentNode().get();
			if (!declStmt.getParentNode().isPresent() || !(declStmt.getParentNode().get() instanceof BlockStmt)) {
				continue;
			}
			BlockStmt enclosingBlock = (BlockStmt) declStmt.getParentNode().get();

			VariableDeclarator var = vde.getVariable(0);
			if (!var.getInitializer().isPresent() || var.getType().isPrimitiveType()
					|| AstTypeUtils.isObjectType(var.getType())) {
				continue;
			}

			Expression init = AstTypeUtils.unwrapEnclosed(var.getInitializer().get());

			boolean hasOuterSelfCast = false;
			Expression candidate = init;
			if (candidate.isCastExpr()
					&& candidate.asCastExpr().getType().asString().equals(var.getType().asString())) {
				candidate = AstTypeUtils.unwrapEnclosedAndObjectCasts(candidate.asCastExpr().getExpression());
				hasOuterSelfCast = true;
			}
			if (!candidate.isMethodCallExpr()) {
				continue;
			}

			MethodCallExpr call = candidate.asMethodCallExpr();
			if (!isGenericTypeVariableReturnCall(call)) {
				continue;
			}

			if (canWidenVariableToObject(var, declStmt, enclosingBlock)) {
				var.setType(StaticJavaParser.parseType("Object"));
				if (hasOuterSelfCast) {
					var.setInitializer(call.clone());
				}
			}
		}
	}

	private static boolean isLikelyReferenceStreamExpression(Expression expr) {
		expr = AstTypeUtils.unwrapEnclosed(expr);
		if (!expr.isMethodCallExpr()) {
			return false;
		}
		MethodCallExpr call = expr.asMethodCallExpr();
		String name = call.getNameAsString();
		if ("stream".equals(name)) {
			if (call.getScope().isPresent() && call.getScope().get().toString().endsWith("Arrays")) {
				return false;
			}
			return true;
		}
		if ("parallelStream".equals(name)) {
			return true;
		}
		if (("filter".equals(name) || "distinct".equals(name) || "sorted".equals(name) || "limit".equals(name)
				|| "skip".equals(name) || "peek".equals(name)) && call.getScope().isPresent()) {
			return isLikelyReferenceStreamExpression(call.getScope().get());
		}
		return false;
	}

	private static boolean canWidenLambdaParamToObject(LambdaExpr lambda, String paramName) {
		List<NameExpr> usages = lambda.getBody().findAll(NameExpr.class,
				n -> paramName.equals(n.getNameAsString()) && !AstTypeUtils.isShadowedBefore(n, lambda, paramName));
		for (NameExpr usage : usages) {
			if (!isUsageSafeAsObject(usage)) {
				return false;
			}
		}
		return true;
	}

	private static boolean isReferenceStreamOrIterableCall(MethodCallExpr call) {
		String methodName = call.getNameAsString();
		boolean isStreamMethod = STREAM_CONTRAVARIANT_METHODS.contains(methodName);
		boolean isForEach = "forEach".equals(methodName);
		boolean isRemoveIf = "removeIf".equals(methodName);
		if ((!isStreamMethod && !isRemoveIf) || !call.getScope().isPresent()) {
			return false;
		}
		Expression scope = AstTypeUtils.unwrapEnclosed(call.getScope().get());
		try {
			ResolvedType scopeType = scope.calculateResolvedType();
			if (scopeType.isReferenceType()) {
				ResolvedReferenceType scopeRef = scopeType.asReferenceType();
				String qName = scopeRef.getQualifiedName();
				if ("java.util.stream.IntStream".equals(qName) || "java.util.stream.LongStream".equals(qName)
						|| "java.util.stream.DoubleStream".equals(qName)) {
					return false;
				}
				if (isStreamMethod && AstTypeUtils.findMatchingAncestor(scopeRef, "java.util.stream.Stream") != null) {
					return true;
				}
				if (isForEach && AstTypeUtils.findMatchingAncestor(scopeRef, "java.lang.Iterable") != null) {
					return true;
				}
				if (isRemoveIf && AstTypeUtils.findMatchingAncestor(scopeRef, "java.util.Collection") != null) {
					return true;
				}
				return false;
			}
		} catch (Exception ignored) {
			// Fall back to syntactic check when symbol solving cannot resolve complex
			// stream chains
		}
		return isStreamMethod && isLikelyReferenceStreamExpression(scope);
	}

	private static boolean isUsageSafeAsObject(NameExpr usage) {
		Expression expr = AstTypeUtils.outermostEnclosed(usage);
		Optional<Node> parentOpt = expr.getParentNode();
		if (!parentOpt.isPresent()) {
			return false;
		}
		Node parent = parentOpt.get();
		if (parent instanceof BinaryExpr) {
			BinaryExpr bin = (BinaryExpr) parent;
			BinaryExpr.Operator op = bin.getOperator();
			if (op != BinaryExpr.Operator.EQUALS && op != BinaryExpr.Operator.NOT_EQUALS) {
				return false;
			}
			Expression other = (bin.getLeft() == expr) ? bin.getRight() : bin.getLeft();
			return AstTypeUtils.isReferenceTypedExpression(other);
		}
		if (parent instanceof InstanceOfExpr) {
			return ((InstanceOfExpr) parent).getExpression() == expr;
		}
		if (parent instanceof CastExpr) {
			return !((CastExpr) parent).getType().isPrimitiveType();
		}
		if (parent instanceof MethodCallExpr) {
			MethodCallExpr call = (MethodCallExpr) parent;
			if (call.getScope().isPresent() && call.getScope().get() == expr) {
				String mName = call.getNameAsString();
				int argc = call.getArguments().size();
				return ("equals".equals(mName) && argc == 1)
						|| (("hashCode".equals(mName) || "toString".equals(mName) || "getClass".equals(mName))
								&& argc == 0);
			}
			for (int i = 0; i < call.getArguments().size(); i++) {
				if (call.getArgument(i) == expr) {
					return doesMethodParamAcceptObject(call, i);
				}
			}
		}
		return false;
	}

	private static boolean doesMethodParamAcceptObject(MethodCallExpr call, int argIndex) {
		String methodName = call.getNameAsString();
		int argc = call.getArguments().size();
		if ("cardinality".equals(methodName) && argc == 2 && argIndex == 0) {
			return true;
		}

		// Inspect the receiver's methods directly so resolution does not depend on
		// inferring the untyped lambda parameter from the enclosing stream expression
		boolean scopeResolved = false;
		if (call.getScope().isPresent()) {
			Expression scope = AstTypeUtils.unwrapEnclosed(call.getScope().get());
			try {
				ResolvedType scopeType = scope.calculateResolvedType();
				if (scopeType.isReferenceType()) {
					scopeResolved = true;
					ResolvedReferenceType scopeRef = scopeType.asReferenceType();
					Map<String, ResolvedType> scopeBindings = AstTypeUtils.collectScopeTypeBindings(scopeRef);
					boolean foundAccepting = false;
					boolean foundNonAccepting = false;
					for (ResolvedMethodDeclaration decl : scopeRef.getAllMethods()) {
						if (!methodName.equals(decl.getName())) {
							continue;
						}
						int numParams = decl.getNumberOfParams();
						boolean matchesArity = numParams == argc || (numParams > 0
								&& decl.getParam(numParams - 1).isVariadic() && argc >= numParams - 1);
						if (!matchesArity) {
							continue;
						}
						int paramIdx = Math.min(argIndex, numParams - 1);
						ResolvedType paramType = decl.getParam(paramIdx).getType();
						if (decl.getParam(paramIdx).isVariadic() && paramType.isArray()) {
							paramType = paramType.asArrayType().getComponentType();
						}
						ResolvedType substituted = AstTypeUtils.substituteTypeVariable(paramType, scopeBindings);
						if (AstTypeUtils.acceptsObject(substituted)) {
							foundAccepting = true;
						} else {
							foundNonAccepting = true;
						}
					}
					return foundAccepting && !foundNonAccepting;
				}
			} catch (Exception e) {
				log.debug("Scope method inspection failed for " + call, e);
			}
		}

		// Fallback only for static calls or when scope symbol resolution fails
		if (!scopeResolved) {
			try {
				ResolvedMethodDeclaration decl = call.resolve();
				int numParams = decl.getNumberOfParams();
				int paramIdx = Math.min(argIndex, numParams - 1);
				if (paramIdx >= 0) {
					ResolvedType paramType = decl.getParam(paramIdx).getType();
					if (decl.getParam(paramIdx).isVariadic() && paramType.isArray()) {
						paramType = paramType.asArrayType().getComponentType();
					}
					return AstTypeUtils.acceptsObject(paramType);
				}
			} catch (Exception ignored) {
				boolean isObjectsEquals = argc == 2 && "equals".equals(methodName) && call.getScope().isPresent()
						&& ("Objects".equals(call.getScope().get().toString())
								|| call.getScope().get().toString().endsWith(".Objects"));
				if (isObjectsEquals) {
					return true;
				}
				return argc == 1 && argIndex == 0
						&& ("contains".equals(methodName) || "containsKey".equals(methodName)
								|| "containsValue".equals(methodName) || "indexOf".equals(methodName)
								|| "lastIndexOf".equals(methodName) || "equals".equals(methodName)
								|| "getCount".equals(methodName) || "isNull".equals(methodName)
								|| "nonNull".equals(methodName));
			}
		}
		return false;
	}

	private static boolean isGenericTypeVariableReturnCall(MethodCallExpr call) {
		if (AstTypeUtils.containsPolyExpression(call)) {
			return false;
		}
		try {
			ResolvedMethodDeclaration decl = call.resolve();
			ResolvedType declaredReturn = decl.getReturnType();
			if (!AstTypeUtils.isTypeVariableOrTypeVariableArray(declaredReturn)) {
				return false;
			}
			ResolvedType baseType = AstTypeUtils.unwrapArrayComponent(declaredReturn);
			if (baseType.isTypeVariable()) {
				ResolvedTypeParameterDeclaration tp = baseType.asTypeVariable().asTypeParameter();
				if (AstTypeUtils.hasNonObjectBound(tp) && !AstTypeUtils.isTypeParamConstrainedByCall(tp, decl, call)) {
					return false;
				}
			}
			return true;
		} catch (Exception e) {
			return AstTypeUtils.hasBridgedGenericCast(call);
		}
	}

	private static boolean canWidenVariableToObject(VariableDeclarator var, Statement declStmt,
			BlockStmt enclosingBlock) {
		String varName = var.getNameAsString();
		NodeList<Statement> stmts = enclosingBlock.getStatements();
		int declIdx = stmts.indexOf(declStmt);
		if (declIdx < 0) {
			return false;
		}
		for (int i = declIdx + 1; i < stmts.size(); i++) {
			Statement stmt = stmts.get(i);
			List<NameExpr> usages = stmt.findAll(NameExpr.class, n -> varName.equals(n.getNameAsString())
					&& !AstTypeUtils.isShadowedBefore(n, enclosingBlock, varName));
			for (NameExpr usage : usages) {
				if (!isUsageSafeAsObject(usage)) {
					return false;
				}
			}
		}
		return true;
	}
}