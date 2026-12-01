package org.toradocu.generator.testcase;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collections;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Optional;
import java.util.Set;

import com.github.javaparser.StaticJavaParser;
import com.github.javaparser.ast.Node;
import com.github.javaparser.ast.NodeList;
import com.github.javaparser.ast.body.Parameter;
import com.github.javaparser.ast.expr.CastExpr;
import com.github.javaparser.ast.expr.EnclosedExpr;
import com.github.javaparser.ast.expr.Expression;
import com.github.javaparser.ast.expr.LambdaExpr;
import com.github.javaparser.ast.expr.MethodCallExpr;
import com.github.javaparser.ast.expr.MethodReferenceExpr;
import com.github.javaparser.ast.expr.NameExpr;
import com.github.javaparser.ast.expr.ObjectCreationExpr;
import com.github.javaparser.ast.stmt.CatchClause;
import com.github.javaparser.ast.type.ClassOrInterfaceType;
import com.github.javaparser.ast.type.Type;
import com.github.javaparser.ast.type.WildcardType;
import com.github.javaparser.resolution.declarations.ResolvedMethodDeclaration;
import com.github.javaparser.resolution.declarations.ResolvedTypeParameterDeclaration;
import com.github.javaparser.resolution.types.ResolvedReferenceType;
import com.github.javaparser.resolution.types.ResolvedType;
import com.github.javaparser.resolution.types.ResolvedWildcard;
import com.github.javaparser.utils.Pair;

/**
 * Stateless AST expression, cast, and JavaParser {@link ResolvedType} helpers
 * shared across test-case instrumentation and sanitization passes.
 */
final class AstTypeUtils {

	private static final Set<String> BOXED_PRIMITIVE_TYPES = Collections.unmodifiableSet(
			new HashSet<>(Arrays.asList("java.lang.Boolean", "java.lang.Byte", "java.lang.Short", "java.lang.Character",
					"java.lang.Integer", "java.lang.Long", "java.lang.Float", "java.lang.Double")));

	private AstTypeUtils() {
	}

	// -------------------------------------------------------------------------
	// AST expression & cast helpers
	// -------------------------------------------------------------------------

	static Expression unwrapEnclosed(Expression expr) {
		Expression current = expr;
		while (current.isEnclosedExpr()) {
			current = current.asEnclosedExpr().getInner();
		}
		return current;
	}

	static Expression unwrapEnclosedAndObjectCasts(Expression expr) {
		Expression current = expr;
		while (true) {
			if (current.isEnclosedExpr()) {
				current = current.asEnclosedExpr().getInner();
			} else if (current.isCastExpr() && isObjectType(current.asCastExpr().getType())) {
				current = current.asCastExpr().getExpression();
			} else {
				return current;
			}
		}
	}

	static boolean isSimpleCastOperand(Expression expr) {
		return expr.isNameExpr() || expr.isFieldAccessExpr() || expr.isMethodCallExpr() || expr.isEnclosedExpr()
				|| expr.isCastExpr() || expr.isObjectCreationExpr() || expr.isArrayAccessExpr() || expr.isThisExpr()
				|| expr.isSuperExpr() || expr.isClassExpr();
	}

	static boolean isObjectType(Type type) {
		String typeName = type.asString();
		return "Object".equals(typeName) || "java.lang.Object".equals(typeName);
	}

	static boolean isObjectCast(Expression expr) {
		Expression current = unwrapEnclosed(expr);
		return current.isCastExpr() && isObjectType(current.asCastExpr().getType());
	}

	static CastExpr castToObject(Expression expr) {
		return new CastExpr(StaticJavaParser.parseType("Object"), parenthesizeForCast(expr));
	}

	static boolean isNullLiteral(Expression expr) {
		return unwrapEnclosed(expr).isNullLiteralExpr();
	}

	static boolean isPrimitiveLiteral(Expression expr) {
		Expression current = unwrapEnclosed(expr);
		return current.isLiteralExpr() && !current.isStringLiteralExpr() && !current.isNullLiteralExpr();
	}

	static boolean isReferenceTypedExpression(Expression expr) {
		Expression current = unwrapEnclosed(expr);
		if (current.isNullLiteralExpr()) {
			return true;
		}
		if (current.isLiteralExpr()) {
			return current.isStringLiteralExpr();
		}
		if (current.isCastExpr()) {
			return !current.asCastExpr().getType().isPrimitiveType();
		}
		ResolvedType resolved = tryResolveType(current);
		return resolved != null && !resolved.isPrimitive();
	}

	static boolean containsPolyExpression(MethodCallExpr call) {
		for (Expression arg : call.getArguments()) {
			if (isPolyArg(arg)) {
				return true;
			}
		}
		return false;
	}

	static boolean isPolyArg(Expression arg) {
		if (!arg.findAll(LambdaExpr.class).isEmpty() || !arg.findAll(MethodReferenceExpr.class).isEmpty()) {
			return true;
		}
		for (ObjectCreationExpr oce : arg.findAll(ObjectCreationExpr.class)) {
			if (oce.getType().getTypeArguments().isPresent() && oce.getType().getTypeArguments().get().isEmpty()) {
				return true;
			}
		}
		return false;
	}

	static String wildcardTopLevelTypeArgs(String typeName) {
		try {
			Type parsed = StaticJavaParser.parseType(typeName);
			Type base = parsed.getElementType();
			if (base.isClassOrInterfaceType()) {
				ClassOrInterfaceType current = base.asClassOrInterfaceType();
				boolean modified = false;
				while (current != null) {
					if (current.getTypeArguments().isPresent()) {
						int argCount = current.getTypeArguments().get().size();
						NodeList<Type> wildcards = new NodeList<>();
						for (int i = 0; i < argCount; i++) {
							wildcards.add(new WildcardType());
						}
						current.setTypeArguments(wildcards);
						modified = true;
					}
					current = current.getScope().orElse(null);
				}
				if (modified) {
					return parsed.asString();
				}
			}
		} catch (Exception ignored) {
			// Fall back to regex if typeName cannot be parsed directly
		}
		return typeName.replaceAll("<[A-Za-z0-9_$? ]+>", "<?>");
	}

	// -------------------------------------------------------------------------
	// SymbolSolver / ResolvedType helpers
	// -------------------------------------------------------------------------

	static ResolvedType tryResolveType(Expression expr) {
		try {
			return expr.calculateResolvedType();
		} catch (Exception e) {
			return null;
		}
	}

	static boolean isJavaLangObject(ResolvedType type) {
		return type.isReferenceType() && "java.lang.Object".equals(type.asReferenceType().getQualifiedName());
	}

	static ResolvedReferenceType findMatchingAncestor(ResolvedReferenceType actualRef,
			String targetQualifiedName) {
		if (actualRef.getQualifiedName().equals(targetQualifiedName)) {
			return actualRef;
		}
		for (ResolvedReferenceType ancestor : actualRef.getAllAncestors()) {
			if (ancestor.getQualifiedName().equals(targetQualifiedName)) {
				return ancestor;
			}
		}
		return null;
	}

	static boolean isSubtypeOf(ResolvedType sub, ResolvedType sup) {
		if (!sub.isReferenceType() || !sup.isReferenceType()) {
			return false;
		}
		if (isJavaLangObject(sup)) {
			return true;
		}
		ResolvedReferenceType supRef = sup.asReferenceType();
		ResolvedReferenceType matching = findMatchingAncestor(sub.asReferenceType(), supRef.getQualifiedName());
		if (matching == null) {
			return false;
		}
		List<Pair<ResolvedTypeParameterDeclaration, ResolvedType>> supParams = supRef.getTypeParametersMap();
		if (supParams.isEmpty()) {
			return true;
		}
		List<Pair<ResolvedTypeParameterDeclaration, ResolvedType>> subParams = matching.getTypeParametersMap();
		if (supParams.size() != subParams.size()) {
			return false;
		}
		for (int i = 0; i < supParams.size(); i++) {
			if (!supParams.get(i).b.describe().equals(subParams.get(i).b.describe())) {
				return false;
			}
		}
		return true;
	}

	static boolean isSameOrRelatedReferenceType(ResolvedType left, ResolvedType right) {
		if (left.describe().equals(right.describe())) {
			return true;
		}
		return isSubtypeOf(left, right) || isSubtypeOf(right, left);
	}

	static boolean isRawSubtypeOf(Expression inner, Type targetType) {
		try {
			ResolvedType innerResolved = inner.calculateResolvedType();
			ResolvedType targetResolved = targetType.resolve();
			if (!innerResolved.isReferenceType() || !targetResolved.isReferenceType()) {
				return false;
			}
			String targetQName = targetResolved.asReferenceType().getQualifiedName();
			if ("java.lang.Object".equals(targetQName)) {
				return true;
			}
			return findMatchingAncestor(innerResolved.asReferenceType(), targetQName) != null;
		} catch (Exception e) {
			return false;
		}
	}

	static boolean isNonWrapperReferenceType(ResolvedType type) {
		if (type.isArray()) {
			return true;
		}
		if (type.isReferenceType()) {
			return !BOXED_PRIMITIVE_TYPES.contains(type.asReferenceType().getQualifiedName());
		}
		return false;
	}

	static boolean isDenotableConcreteType(ResolvedType type) {
		return isDenotableConcreteType(type, false);
	}

	static boolean isDenotableConcreteType(ResolvedType type, boolean allowWildcard) {
		if (type.isPrimitive()) {
			return true;
		}
		if (type.isArray()) {
			return isDenotableConcreteType(type.asArrayType().getComponentType(), false);
		}
		if (type.isWildcard()) {
			if (!allowWildcard) {
				return false;
			}
			ResolvedWildcard wc = type.asWildcard();
			return !wc.isBounded() || isDenotableConcreteType(wc.getBoundedType(), false);
		}
		if (type.isReferenceType()) {
			ResolvedReferenceType ref = type.asReferenceType();
			if (ref.getQualifiedName().matches(".*\\$[0-9]+.*")) {
				return false; // anonymous/local class
			}
			for (Pair<ResolvedTypeParameterDeclaration, ResolvedType> arg : ref.getTypeParametersMap()) {
				if (!isDenotableConcreteType(arg.b, true)) {
					return false;
				}
			}
			return true;
		}
		return false;
	}

	static Map<String, ResolvedType> collectScopeTypeBindings(ResolvedReferenceType scopeRef) {
		Map<String, ResolvedType> bindings = new HashMap<>();
		addTypeParameterBindings(scopeRef, bindings);
		for (ResolvedReferenceType ancestor : scopeRef.getAllAncestors()) {
			addTypeParameterBindings(ancestor, bindings);
		}
		return bindings;
	}

	private static void addTypeParameterBindings(ResolvedReferenceType ref, Map<String, ResolvedType> bindings) {
		if (ref.isRawType()) {
			return;
		}
		for (Pair<ResolvedTypeParameterDeclaration, ResolvedType> tp : ref.getTypeParametersMap()) {
			bindings.putIfAbsent(tp.a.getQualifiedName(), tp.b);
		}
	}

	static ResolvedType substituteTypeVariable(ResolvedType type, Map<String, ResolvedType> bindings) {
		ResolvedType current = type;
		for (int depth = 0; depth < 8 && current.isTypeVariable(); depth++) {
			ResolvedType mapped = bindings.get(current.asTypeVariable().qualifiedName());
			if (mapped == null || mapped.equals(current)) {
				break;
			}
			current = mapped;
		}
		return current;
	}

	static boolean acceptsObject(ResolvedType type) {
		if (isJavaLangObject(type)) {
			return true;
		}
		if (type.isWildcard()) {
			ResolvedWildcard wc = type.asWildcard();
			return wc.isSuper() && isJavaLangObject(wc.getBoundedType());
		}
		return false;
	}

	static ResolvedType unwrapArrayComponent(ResolvedType type) {
		ResolvedType current = type;
		while (current.isArray()) {
			current = current.asArrayType().getComponentType();
		}
		return current;
	}

	static boolean isTypeVariableOrTypeVariableArray(ResolvedType type) {
		return unwrapArrayComponent(type).isTypeVariable();
	}

	static boolean hasNonObjectBound(ResolvedTypeParameterDeclaration tp) {
		for (ResolvedTypeParameterDeclaration.Bound bound : tp.getBounds()) {
			if (!isJavaLangObject(bound.getType())) {
				return true;
			}
		}
		return false;
	}

	static boolean mentionsTypeVariable(ResolvedType type, String tpQName, int depth) {
		if (depth > 8) {
			return false;
		}
		if (type.isTypeVariable()) {
			return tpQName.equals(type.asTypeVariable().qualifiedName());
		}
		if (type.isArray()) {
			return mentionsTypeVariable(type.asArrayType().getComponentType(), tpQName, depth + 1);
		}
		if (type.isWildcard()) {
			ResolvedWildcard wc = type.asWildcard();
			return wc.isBounded() && mentionsTypeVariable(wc.getBoundedType(), tpQName, depth + 1);
		}
		if (type.isReferenceType()) {
			for (Pair<ResolvedTypeParameterDeclaration, ResolvedType> arg : type.asReferenceType()
					.getTypeParametersMap()) {
				if (mentionsTypeVariable(arg.b, tpQName, depth + 1)) {
					return true;
				}
			}
		}
		return false;
	}

	static boolean isSubtypeCompatible(ResolvedType sub, ResolvedType sup) {
		if (sub.isNull()) {
			return !sup.isPrimitive();
		}
		if (sub.describe().equals(sup.describe())) {
			return true;
		}
		if (sub.isTypeVariable() || sup.isTypeVariable()) {
			return true;
		}
		if (isJavaLangObject(sup)) {
			return true;
		}
		if (sub.isPrimitive()) {
			if (sup.isPrimitive()) {
				return sub.describe().equals(sup.describe());
			}
			return sup.isReferenceType() && isBoxedSubtypeOf(sub.describe(), sup.asReferenceType());
		}
		if (sub.isArray()) {
			if (sup.isArray()) {
				ResolvedType subComp = sub.asArrayType().getComponentType();
				ResolvedType supComp = sup.asArrayType().getComponentType();
				if (subComp.isPrimitive() || supComp.isPrimitive()) {
					return subComp.describe().equals(supComp.describe());
				}
				return isSubtypeCompatible(subComp, supComp);
			}
			if (sup.isReferenceType()) {
				String supQName = sup.asReferenceType().getQualifiedName();
				return "java.lang.Object".equals(supQName) || "java.lang.Cloneable".equals(supQName)
						|| "java.io.Serializable".equals(supQName);
			}
			return false;
		}
		if (!sub.isReferenceType() || !sup.isReferenceType()) {
			return false;
		}
		ResolvedReferenceType supRef = sup.asReferenceType();
		ResolvedReferenceType matching = findMatchingAncestor(sub.asReferenceType(), supRef.getQualifiedName());
		if (matching == null) {
			return false;
		}
		List<Pair<ResolvedTypeParameterDeclaration, ResolvedType>> supParams = supRef.getTypeParametersMap();
		if (supRef.isRawType() || matching.isRawType() || supParams.isEmpty()) {
			return true;
		}
		List<Pair<ResolvedTypeParameterDeclaration, ResolvedType>> subParams = matching.getTypeParametersMap();
		if (supParams.size() != subParams.size()) {
			return false;
		}
		for (int i = 0; i < supParams.size(); i++) {
			if (!isTypeArgContained(subParams.get(i).b, supParams.get(i).b)) {
				return false;
			}
		}
		return true;
	}

	private static boolean isTypeArgContained(ResolvedType subArg, ResolvedType supArg) {
		if (supArg.isWildcard()) {
			ResolvedWildcard supWc = supArg.asWildcard();
			if (!supWc.isBounded()) {
				return true;
			}
			if (supWc.isExtends()) {
				if (subArg.isWildcard()) {
					ResolvedWildcard subWc = subArg.asWildcard();
					return (subWc.isBounded() && subWc.isExtends()
							&& isSubtypeCompatible(subWc.getBoundedType(), supWc.getBoundedType()))
							|| isJavaLangObject(supWc.getBoundedType());
				}
				return isSubtypeCompatible(subArg, supWc.getBoundedType());
			}
			// ? super B
			if (subArg.isWildcard()) {
				ResolvedWildcard subWc = subArg.asWildcard();
				return subWc.isBounded() && subWc.isSuper()
						&& isSubtypeCompatible(supWc.getBoundedType(), subWc.getBoundedType());
			}
			return isSubtypeCompatible(supWc.getBoundedType(), subArg);
		}
		if (supArg.isTypeVariable()) {
			return true;
		}
		if (subArg.isWildcard()) {
			return false;
		}
		return subArg.describe().equals(supArg.describe());
	}

	static boolean isBoxedSubtypeOf(String primitiveName, ResolvedReferenceType supRef) {
		String boxedQName;
		boolean isNumeric = false;
		switch (primitiveName) {
		case "boolean":
			boxedQName = "java.lang.Boolean";
			break;
		case "byte":
			boxedQName = "java.lang.Byte";
			isNumeric = true;
			break;
		case "short":
			boxedQName = "java.lang.Short";
			isNumeric = true;
			break;
		case "char":
			boxedQName = "java.lang.Character";
			break;
		case "int":
			boxedQName = "java.lang.Integer";
			isNumeric = true;
			break;
		case "long":
			boxedQName = "java.lang.Long";
			isNumeric = true;
			break;
		case "float":
			boxedQName = "java.lang.Float";
			isNumeric = true;
			break;
		case "double":
			boxedQName = "java.lang.Double";
			isNumeric = true;
			break;
		default:
			return false;
		}
		String supQName = supRef.getQualifiedName();
		if (boxedQName.equals(supQName) || "java.lang.Object".equals(supQName)
				|| "java.io.Serializable".equals(supQName)) {
			return true;
		}
		if (isNumeric && "java.lang.Number".equals(supQName)) {
			return true;
		}
		if ("java.lang.Comparable".equals(supQName)) {
			if (supRef.isRawType() || supRef.getTypeParametersMap().isEmpty()) {
				return true;
			}
			ResolvedType compArg = supRef.getTypeParametersMap().get(0).b;
			if (compArg.isWildcard()) {
				ResolvedWildcard wc = compArg.asWildcard();
				if (!wc.isBounded()) {
					return true;
				}
				return wc.getBoundedType().describe().equals(boxedQName) || isJavaLangObject(wc.getBoundedType());
			}
			return compArg.describe().equals(boxedQName) || compArg.isTypeVariable();
		}
		return false;
	}

	static boolean isDirectlyAssignableWithScope(ResolvedType formal, ResolvedType actual,
			Map<String, ResolvedType> scopeBindings, int depth) {
		if (depth > 8 || actual.isNull()) {
			return true;
		}
		if (formal.isTypeVariable()) {
			ResolvedType bound = scopeBindings.get(formal.asTypeVariable().qualifiedName());
			return bound == null || isDirectlyAssignableWithScope(bound, actual, scopeBindings, depth + 1);
		}
		if (formal.isReferenceType() && actual.isReferenceType()) {
			ResolvedReferenceType formalRef = formal.asReferenceType();
			ResolvedReferenceType actualRef = actual.asReferenceType();
			if (formalRef.isRawType() || actualRef.isRawType()) {
				return true;
			}
			ResolvedReferenceType matching = findMatchingAncestor(actualRef, formalRef.getQualifiedName());
			if (matching == null) {
				return false;
			}
			if (matching.isRawType()) {
				return true;
			}
			List<Pair<ResolvedTypeParameterDeclaration, ResolvedType>> formalParams = formalRef.getTypeParametersMap();
			List<Pair<ResolvedTypeParameterDeclaration, ResolvedType>> actualParams = matching.getTypeParametersMap();
			if (formalParams.size() != actualParams.size()) {
				return true;
			}
			for (int i = 0; i < formalParams.size(); i++) {
				ResolvedType fArg = formalParams.get(i).b;
				ResolvedType aArg = actualParams.get(i).b;
				if (fArg.isWildcard()) {
					ResolvedWildcard fWc = fArg.asWildcard();
					if (!fWc.isBounded()) {
						continue;
					}
					ResolvedType resolvedBound = substituteTypeVariable(fWc.getBoundedType(), scopeBindings);
					if (resolvedBound.isTypeVariable()) {
						continue;
					}
					if (fWc.isExtends()) {
						if (aArg.isWildcard()) {
							ResolvedWildcard aWc = aArg.asWildcard();
							if (!isJavaLangObject(resolvedBound) && !(aWc.isBounded() && aWc.isExtends()
									&& isSubtypeCompatible(aWc.getBoundedType(), resolvedBound))) {
								return false;
							}
						} else if (!isSubtypeCompatible(aArg, resolvedBound)) {
							return false;
						}
					} else {
						if (aArg.isWildcard()) {
							ResolvedWildcard aWc = aArg.asWildcard();
							if (!(aWc.isBounded() && aWc.isSuper()
									&& isSubtypeCompatible(resolvedBound, aWc.getBoundedType()))) {
								return false;
							}
						} else if (!isSubtypeCompatible(resolvedBound, aArg)) {
							return false;
						}
					}
				} else {
					ResolvedType resolvedFormalArg = substituteTypeVariable(fArg, scopeBindings);
					if (resolvedFormalArg.isTypeVariable()) {
						continue;
					}
					if (aArg.isWildcard() || !aArg.describe().equals(resolvedFormalArg.describe())) {
						return false;
					}
				}
			}
		}
		return true;
	}

	static boolean hasOnlyObjectTypeArgsFor(Expression inner, Type targetType) {
		try {
			ResolvedType innerResolved = inner.calculateResolvedType();
			ResolvedType targetResolved = targetType.resolve();
			if (!innerResolved.isReferenceType() || !targetResolved.isReferenceType()) {
				return false;
			}
			ResolvedReferenceType matchingAncestor = findMatchingAncestor(innerResolved.asReferenceType(),
					targetResolved.asReferenceType().getQualifiedName());
			if (matchingAncestor == null || matchingAncestor.getTypeParametersMap().isEmpty()) {
				return false;
			}
			for (Pair<ResolvedTypeParameterDeclaration, ResolvedType> tp : matchingAncestor.getTypeParametersMap()) {
				if (!isJavaLangObject(tp.b)) {
					return false;
				}
			}
			return true;
		} catch (Exception e) {
			return false;
		}
	}

	static boolean isTypeParamConstrainedByCall(ResolvedTypeParameterDeclaration tp, ResolvedMethodDeclaration decl,
			MethodCallExpr call) {
		if (call.getTypeArguments().isPresent() && !call.getTypeArguments().get().isEmpty()) {
			return true;
		}
		if (!tp.declaredOnMethod()) {
			return true;
		}
		String tpQName = tp.getQualifiedName();
		int count = Math.min(decl.getNumberOfParams(), call.getArguments().size());
		for (int i = 0; i < count; i++) {
			if (!isNullLiteral(call.getArgument(i)) && mentionsTypeVariable(decl.getParam(i).getType(), tpQName, 0)) {
				return true;
			}
		}
		return false;
	}

	static boolean hasBridgedGenericCast(MethodCallExpr call) {
		for (Expression arg : call.getArguments()) {
			for (CastExpr cast : arg.findAll(CastExpr.class)) {
				if (cast.getType().isClassOrInterfaceType()
						&& cast.getType().asClassOrInterfaceType().getTypeArguments().isPresent()
						&& isObjectCast(cast.getExpression())) {
					return true;
				}
			}
		}
		return false;
	}

	static boolean isShadowedBefore(NameExpr nameExpr, Node boundary, String varName) {
		Optional<Node> current = nameExpr.getParentNode();
		while (current.isPresent() && current.get() != boundary) {
			Node n = current.get();
			if (n instanceof LambdaExpr) {
				for (Parameter p : ((LambdaExpr) n).getParameters()) {
					if (varName.equals(p.getNameAsString())) {
						return true;
					}
				}
			} else if (n instanceof CatchClause
					&& varName.equals(((CatchClause) n).getParameter().getNameAsString())) {
				return true;
			}
			current = n.getParentNode();
		}
		return false;
	}

 	static Optional<String> describeWithBindings(ResolvedType type, Map<String, ResolvedType> bindings) {
		if (type.isPrimitive()) {
			return Optional.of(type.describe());
		}
		if (type.isArray()) {
			return describeWithBindings(type.asArrayType().getComponentType(), bindings).map(s -> s + "[]");
		}
		if (type.isTypeVariable()) {
			ResolvedType bound = bindings.get(type.asTypeVariable().qualifiedName());
			if (bound != null && isDenotableConcreteType(bound)) {
				return Optional.of(bound.describe());
			}
			return Optional.empty();
		}
		if (type.isWildcard()) {
			ResolvedWildcard wc = type.asWildcard();
			if (!wc.isBounded()) {
				return Optional.empty();
			}
			Optional<String> boundDesc = describeWithBindings(wc.getBoundedType(), bindings);
			if (!boundDesc.isPresent()) {
				return Optional.empty();
			}
			String prefix = wc.isExtends() ? "? extends " : "? super ";
			return Optional.of(prefix + boundDesc.get());
		}
		if (type.isReferenceType()) {
			ResolvedReferenceType ref = type.asReferenceType();
			String qName = ref.getQualifiedName();
			if (qName.matches(".*\\$[0-9]+.*")) {
				return Optional.empty();
			}
			if (ref.isRawType() || ref.getTypeParametersMap().isEmpty()) {
				return Optional.of(qName);
			}
			List<String> args = new ArrayList<>();
			for (Pair<ResolvedTypeParameterDeclaration, ResolvedType> param : ref.getTypeParametersMap()) {
				Optional<String> argDesc = describeWithBindings(param.b, bindings);
				if (!argDesc.isPresent()) {
					return Optional.empty();
				}
				args.add(argDesc.get());
			}
			return Optional.of(qName + "<" + String.join(", ", args) + ">");
		}
		return Optional.empty();
	}

	static Map<String, ResolvedType> inferTypeVariablesFromArgs(MethodCallExpr callExpr,
			ResolvedMethodDeclaration decl) {
		Map<String, ResolvedType> bindings = new HashMap<>();
		Set<String> conflicts = new HashSet<>();
		int count = Math.min(decl.getNumberOfParams(), callExpr.getArguments().size());
		for (int i = 0; i < count; i++) {
			if (decl.getParam(i).isVariadic()) {
				continue;
			}
			try {
				ResolvedType formal = decl.getParam(i).getType();
				ResolvedType actual = callExpr.getArgument(i).calculateResolvedType();
				matchTypeVariables(formal, actual, bindings, conflicts);
			} catch (Exception ignored) {
				// Skip arguments that fail symbol resolution
			}
		}
		return bindings;
	}

	private static void matchTypeVariables(ResolvedType formal, ResolvedType actual, Map<String, ResolvedType> bindings,
			Set<String> conflicts) {
		if (actual.isNull()) {
			return;
		}
		if (formal.isTypeVariable()) {
			bindTypeVariable(formal.asTypeVariable().qualifiedName(), actual, bindings, conflicts);
			return;
		}
		if (formal.isWildcard()) {
			ResolvedWildcard formalWc = formal.asWildcard();
			if (!formalWc.isBounded()) {
				return;
			}
			if (actual.isWildcard()) {
				ResolvedWildcard actualWc = actual.asWildcard();
				if (actualWc.isBounded()) {
					matchTypeVariables(formalWc.getBoundedType(), actualWc.getBoundedType(), bindings, conflicts);
				}
			} else {
				matchTypeVariables(formalWc.getBoundedType(), actual, bindings, conflicts);
			}
			return;
		}
		if (formal.isArray() && actual.isArray()) {
			matchTypeVariables(formal.asArrayType().getComponentType(), actual.asArrayType().getComponentType(),
					bindings, conflicts);
			return;
		}
		if (formal.isReferenceType() && actual.isReferenceType()) {
			ResolvedReferenceType formalRef = formal.asReferenceType();
			ResolvedReferenceType actualRef = actual.asReferenceType();
			ResolvedReferenceType matchingActual = findMatchingAncestor(actualRef, formalRef.getQualifiedName());
			if (matchingActual == null) {
				return;
			}
			List<Pair<ResolvedTypeParameterDeclaration, ResolvedType>> formalParams = formalRef.getTypeParametersMap();
			List<Pair<ResolvedTypeParameterDeclaration, ResolvedType>> actualParams = matchingActual
					.getTypeParametersMap();
			if (formalParams.size() == actualParams.size()) {
				for (int i = 0; i < formalParams.size(); i++) {
					matchTypeVariables(formalParams.get(i).b, actualParams.get(i).b, bindings, conflicts);
				}
			}
		}
	}

	private static void bindTypeVariable(String qName, ResolvedType actual, Map<String, ResolvedType> bindings,
			Set<String> conflicts) {
		if (conflicts.contains(qName)) {
			return;
		}
		if (!isDenotableConcreteType(actual, false)) {
			conflicts.add(qName);
			bindings.remove(qName);
			return;
		}
		ResolvedType existing = bindings.get(qName);
		if (existing == null || existing.describe().equals(actual.describe())) {
			bindings.put(qName, actual);
			return;
		}
		if (isSubtypeOf(existing, actual)) {
			bindings.put(qName, actual);
		} else if (!isSubtypeOf(actual, existing)) {
			// Incompatible heterogeneous arguments: fall back to wildcard return type
			conflicts.add(qName);
			bindings.remove(qName);
		}
	}

	static ResolvedType getFormalTypeForArg(ResolvedMethodDeclaration decl, int argIdx, int argCount, Expression arg) {
		int numParams = decl.getNumberOfParams();
		if (numParams == 0) {
			return null;
		}
		int paramIdx = Math.min(argIdx, numParams - 1);
		ResolvedType formal = decl.getParam(paramIdx).getType();
		if (decl.getParam(paramIdx).isVariadic() && formal.isArray()) {
			ResolvedType actual = tryResolveType(arg);
			if (argIdx == numParams - 1 && argCount == numParams && actual != null && actual.isArray()) {
				return formal;
			}
			return formal.asArrayType().getComponentType();
		}
		return formal;
	}

	static String getParameterizedFormalRawName(ResolvedType formal) {
		if (formal.isReferenceType()) {
			ResolvedReferenceType ref = formal.asReferenceType();
			if (!ref.isRawType() && !ref.getTypeParametersMap().isEmpty()) {
				return ref.getQualifiedName();
			}
		}
		return null;
	}

	static String getErasedReturnQualifiedName(ResolvedType ret) {
		if (ret.isReferenceType()) {
			return ret.asReferenceType().getQualifiedName();
		}
		if (ret.isTypeVariable()) {
			List<ResolvedTypeParameterDeclaration.Bound> bounds = ret.asTypeVariable().asTypeParameter().getBounds();
			if (!bounds.isEmpty() && bounds.get(0).getType().isReferenceType()) {
				return bounds.get(0).getType().asReferenceType().getQualifiedName();
			}
			return "java.lang.Object";
		}
		return null;
	}

	static boolean mentionsAnyTypeVariable(ResolvedType type, Set<String> tpQNames, int depth) {
		for (String qName : tpQNames) {
			if (mentionsTypeVariable(type, qName, depth)) {
				return true;
			}
		}
		return false;
	}

	static boolean isWildcardCastArg(Expression arg) {
		Expression current = unwrapEnclosed(arg);
		return current.isCastExpr() && !current.asCastExpr().getType().findAll(WildcardType.class).isEmpty();
	}

	static boolean hasUnboundedOrSuperWildcardCast(Expression arg) {
		Expression current = unwrapEnclosed(arg);
		if (!current.isCastExpr() || !current.asCastExpr().getType().isClassOrInterfaceType()) {
			return false;
		}
		for (WildcardType wc : current.asCastExpr().getType().findAll(WildcardType.class)) {
			if (!wc.getExtendedType().isPresent()) {
				return true; // unbounded ? or ? super X
			}
		}
		return false;
	}

	static ClassOrInterfaceType stripTypeArguments(ClassOrInterfaceType type) {
		ClassOrInterfaceType current = type;
		while (current != null) {
			current.setTypeArguments((NodeList<Type>) null);
			current = current.getScope().orElse(null);
		}
		return type;
	}

	static CastExpr wrapWithRawCast(Expression expr, Type rawType) {
		Expression inner = unwrapEnclosedAndObjectCasts(expr);
		if (inner.isNullLiteralExpr()) {
			return new CastExpr(rawType.clone(), inner.clone());
		}
		return new CastExpr(rawType.clone(), castToObject(inner));
	}

	static CastExpr wrapWithRawCast(Expression arg, String rawQName) {
		Expression current = unwrapEnclosed(arg);

		Type rawAstType = null;
		Expression inner = current;
		if (current.isCastExpr() && current.asCastExpr().getType().isClassOrInterfaceType()) {
			ResolvedType castResolved = tryResolveType(current);
			if (castResolved != null && castResolved.isReferenceType()
					&& rawQName.equals(castResolved.asReferenceType().getQualifiedName())) {
				rawAstType = stripTypeArguments(current.asCastExpr().getType().asClassOrInterfaceType().clone());
				inner = unwrapEnclosedAndObjectCasts(current.asCastExpr().getExpression());
			} else if (!current.asCastExpr().getType().findAll(WildcardType.class).isEmpty()) {
				inner = unwrapEnclosedAndObjectCasts(current.asCastExpr().getExpression());
			}
		}
		if (rawAstType == null) {
			rawAstType = StaticJavaParser.parseType(rawQName.replace('$', '.'));
		}
		return wrapWithRawCast(inner, rawAstType);
	}

	static boolean isRawIterableCast(Expression expr) {
		expr = unwrapEnclosed(expr);
		if (!expr.isCastExpr()) {
			return false;
		}
		String typeName = expr.asCastExpr().getType().asString();
		return "Iterable".equals(typeName) || "java.lang.Iterable".equals(typeName);
	}

	static String getErasableGenericFormalRawName(ResolvedType formal) {
		String direct = getParameterizedFormalRawName(formal);
		if (direct != null) {
			return direct;
		}
		if (formal.isTypeVariable()) {
			for (ResolvedTypeParameterDeclaration.Bound bound : formal.asTypeVariable().asTypeParameter().getBounds()) {
				String fromBound = getParameterizedFormalRawName(bound.getType());
				if (fromBound != null) {
					return fromBound;
				}
			}
		}
		return null;
	}

	static Expression outermostEnclosed(Expression expr) {
		while (expr.getParentNode().isPresent() && expr.getParentNode().get() instanceof EnclosedExpr) {
			expr = (EnclosedExpr) expr.getParentNode().get();
		}
		return expr;
	}

	static Expression parenthesizeForCast(Expression expr) {
		return isSimpleCastOperand(expr) ? expr.clone() : new EnclosedExpr(expr.clone());
	}
}