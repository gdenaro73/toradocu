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
import com.github.javaparser.resolution.declarations.ResolvedReferenceTypeDeclaration;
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
		return current.isBooleanLiteralExpr() || current.isCharLiteralExpr() || current.isIntegerLiteralExpr()
				|| current.isLongLiteralExpr() || current.isDoubleLiteralExpr();
	}

	static boolean isReferenceTypedExpression(Expression expr) {
		Expression current = unwrapEnclosed(expr);
		if (current.isNullLiteralExpr() || current.isStringLiteralExpr()) {
			return true;
		}
		if (isPrimitiveLiteral(current)) {
			return false;
		}
		if (current.isCastExpr()) {
			return !current.asCastExpr().getType().isPrimitiveType();
		}
		ResolvedType resolved = tryResolveType(current);
		return resolved != null && !resolved.isPrimitive() && !resolved.isVoid();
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
		return typeName.replaceAll("<[A-Za-z0-9_$.?, ]+>", "<?>");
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

	private static List<ResolvedReferenceType> getAllAncestorsSafe(ResolvedReferenceType ref) {
		try {
			return ref.getAllAncestors();
		} catch (Exception e) {
			return Collections.emptyList();
		}
	}

	private static boolean isEnumType(ResolvedReferenceType ref) {
		try {
			return ref.getTypeDeclaration().map(ResolvedReferenceTypeDeclaration::isEnum).orElse(false);
		} catch (Exception e) {
			return false;
		}
	}

	private static boolean isAnonymousOrLocalClassName(String qName) {
		return qName.matches(".*\\$[0-9]+.*") || qName.startsWith("Anonymous-") || qName.contains(".Anonymous-");
	}

	static ResolvedReferenceType findMatchingAncestor(ResolvedReferenceType actualRef, String targetQualifiedName) {
		if (actualRef.getQualifiedName().equals(targetQualifiedName)) {
			return actualRef;
		}
		for (ResolvedReferenceType ancestor : getAllAncestorsSafe(actualRef)) {
			if (ancestor.getQualifiedName().equals(targetQualifiedName)) {
				return ancestor;
			}
		}
		return null;
	}

	static boolean isSubtypeOf(ResolvedType sub, ResolvedType sup) {
		if (sub.isArray()) {
			if (sup.isArray()) {
				ResolvedType subComp = sub.asArrayType().getComponentType();
				ResolvedType supComp = sup.asArrayType().getComponentType();
				if (subComp.isPrimitive() || supComp.isPrimitive()) {
					return subComp.describe().equals(supComp.describe());
				}
				return isSubtypeOf(subComp, supComp);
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
		if (isJavaLangObject(sup)) {
			return true;
		}
		ResolvedReferenceType supRef = sup.asReferenceType();
		if (isEnumType(sub.asReferenceType())) {
			String supQName = supRef.getQualifiedName();
			if ("java.io.Serializable".equals(supQName)) {
				return true;
			}
			if ("java.lang.Enum".equals(supQName) || "java.lang.Comparable".equals(supQName)) {
				List<Pair<ResolvedTypeParameterDeclaration, ResolvedType>> supParams = supRef.getTypeParametersMap();
				if (supRef.isRawType() || supParams.isEmpty()) {
					return true;
				}
				return isTypeArgContained(sub, supParams.get(0).b);
			}
		}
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
			if (innerResolved.isArray()) {
				if (targetResolved.isReferenceType()) {
					String targetQName = targetResolved.asReferenceType().getQualifiedName();
					return "java.lang.Object".equals(targetQName) || "java.lang.Cloneable".equals(targetQName)
							|| "java.io.Serializable".equals(targetQName);
				}
				if (targetResolved.isArray()) {
					return isSubtypeCompatible(innerResolved, targetResolved);
				}
				return false;
			}
			if (!innerResolved.isReferenceType() || !targetResolved.isReferenceType()) {
				return false;
			}
			String targetQName = targetResolved.asReferenceType().getQualifiedName();
			if ("java.lang.Object".equals(targetQName)) {
				return true;
			}
			if (isEnumType(innerResolved.asReferenceType()) && ("java.lang.Enum".equals(targetQName)
					|| "java.lang.Comparable".equals(targetQName) || "java.io.Serializable".equals(targetQName))) {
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
			if (isAnonymousOrLocalClassName(ref.getQualifiedName())) {
				return false; // anonymous/local class
			}
			if (ref.isRawType()) {
				return true;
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
		for (ResolvedReferenceType ancestor : getAllAncestorsSafe(scopeRef)) {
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
			ResolvedReferenceType ref = type.asReferenceType();
			if (ref.isRawType()) {
				return false;
			}
			for (Pair<ResolvedTypeParameterDeclaration, ResolvedType> arg : ref.getTypeParametersMap()) {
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
		if (sup.isPrimitive()) {
			if (sub.isPrimitive()) {
				return isPrimitiveWidening(sub.describe(), sup.describe());
			}
			if (sub.isReferenceType()) {
				String unboxed = unboxedPrimitiveName(sub.asReferenceType().getQualifiedName());
				return unboxed != null && isPrimitiveWidening(unboxed, sup.describe());
			}
			return false;
		}
		if (sub.isTypeVariable() || sup.isTypeVariable()) {
			return true;
		}
		if (isJavaLangObject(sup)) {
			return true;
		}
		if (sub.isPrimitive()) {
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
		if (isEnumType(sub.asReferenceType())) {
			String supQName = supRef.getQualifiedName();
			if ("java.io.Serializable".equals(supQName)) {
				return true;
			}
			if ("java.lang.Enum".equals(supQName) || "java.lang.Comparable".equals(supQName)) {
				List<Pair<ResolvedTypeParameterDeclaration, ResolvedType>> supParams = supRef.getTypeParametersMap();
				if (supRef.isRawType() || supParams.isEmpty()) {
					return true;
				}
				return isTypeArgContained(sub, supParams.get(0).b);
			}
		}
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
		return isTypeArgEqualOrUnifiable(subArg, supArg, 0);
	}

	private static boolean isTypeArgEqualOrUnifiable(ResolvedType a, ResolvedType b, int depth) {
		if (depth > 8) {
			return true;
		}
		if (a.describe().equals(b.describe())) {
			return true;
		}
		if (a.isTypeVariable() || b.isTypeVariable()) {
			return true;
		}
		if (a.isArray() && b.isArray()) {
			return isTypeArgEqualOrUnifiable(a.asArrayType().getComponentType(), b.asArrayType().getComponentType(),
					depth + 1);
		}
		if (a.isWildcard() && b.isWildcard()) {
			ResolvedWildcard aWc = a.asWildcard();
			ResolvedWildcard bWc = b.asWildcard();
			if (!aWc.isBounded() && !bWc.isBounded()) {
				return true;
			}
			if (aWc.isBounded() && bWc.isBounded() && aWc.isExtends() == bWc.isExtends()
					&& aWc.isSuper() == bWc.isSuper()) {
				return isTypeArgEqualOrUnifiable(aWc.getBoundedType(), bWc.getBoundedType(), depth + 1);
			}
			return false;
		}
		if (a.isReferenceType() && b.isReferenceType()) {
			ResolvedReferenceType aRef = a.asReferenceType();
			ResolvedReferenceType bRef = b.asReferenceType();
			if (!aRef.getQualifiedName().equals(bRef.getQualifiedName())) {
				return false;
			}
			if (aRef.isRawType() || bRef.isRawType()) {
				return aRef.isRawType() == bRef.isRawType();
			}
			List<Pair<ResolvedTypeParameterDeclaration, ResolvedType>> aParams = aRef.getTypeParametersMap();
			List<Pair<ResolvedTypeParameterDeclaration, ResolvedType>> bParams = bRef.getTypeParametersMap();
			if (aParams.size() != bParams.size()) {
				return false;
			}
			for (int i = 0; i < aParams.size(); i++) {
				if (!isTypeArgEqualOrUnifiable(aParams.get(i).b, bParams.get(i).b, depth + 1)) {
					return false;
				}
			}
			return true;
		}
		return false;
	}

	private static String boxedQualifiedName(String primitiveName) {
		switch (primitiveName) {
		case "boolean":
			return "java.lang.Boolean";
		case "byte":
			return "java.lang.Byte";
		case "short":
			return "java.lang.Short";
		case "char":
			return "java.lang.Character";
		case "int":
			return "java.lang.Integer";
		case "long":
			return "java.lang.Long";
		case "float":
			return "java.lang.Float";
		case "double":
			return "java.lang.Double";
		default:
			return null;
		}
	}

	private static String unboxedPrimitiveName(String boxedQName) {
		switch (boxedQName) {
		case "java.lang.Boolean":
			return "boolean";
		case "java.lang.Byte":
			return "byte";
		case "java.lang.Short":
			return "short";
		case "java.lang.Character":
			return "char";
		case "java.lang.Integer":
			return "int";
		case "java.lang.Long":
			return "long";
		case "java.lang.Float":
			return "float";
		case "java.lang.Double":
			return "double";
		default:
			return null;
		}
	}

	private static boolean isNumericPrimitive(String primitiveName) {
		return "byte".equals(primitiveName) || "short".equals(primitiveName) || "int".equals(primitiveName)
				|| "long".equals(primitiveName) || "float".equals(primitiveName) || "double".equals(primitiveName);
	}

	private static boolean isPrimitiveWidening(String subPrim, String supPrim) {
		if (subPrim.equals(supPrim)) {
			return true;
		}
		switch (subPrim) {
		case "byte":
			return "short".equals(supPrim) || "int".equals(supPrim) || "long".equals(supPrim) || "float".equals(supPrim)
					|| "double".equals(supPrim);
		case "short":
		case "char":
			return "int".equals(supPrim) || "long".equals(supPrim) || "float".equals(supPrim)
					|| "double".equals(supPrim);
		case "int":
			return "long".equals(supPrim) || "float".equals(supPrim) || "double".equals(supPrim);
		case "long":
			return "float".equals(supPrim) || "double".equals(supPrim);
		case "float":
			return "double".equals(supPrim);
		default:
			return false;
		}
	}

	static boolean isBoxedSubtypeOf(String primitiveName, ResolvedReferenceType supRef) {
		String boxedQName = boxedQualifiedName(primitiveName);
		if (boxedQName == null) {
			return false;
		}
		boolean isNumeric = isNumericPrimitive(primitiveName);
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
				ResolvedType bound = wc.getBoundedType();
				if (bound.isTypeVariable() || bound.describe().equals(boxedQName)) {
					return true;
				}
				return wc.isExtends() && (isJavaLangObject(bound)
						|| (bound.isReferenceType() && isBoxedSubtypeOf(primitiveName, bound.asReferenceType())));
			}
			return compArg.describe().equals(boxedQName) || compArg.isTypeVariable();
		}
		return false;
	}

	static boolean isDirectlyAssignableWithScope(ResolvedType formal, ResolvedType actual,
			Map<String, ResolvedType> scopeBindings, int depth) {
		if (depth > 8) {
			return true;
		}
		if (actual.isNull()) {
			return !formal.isPrimitive();
		}
		if (formal.isTypeVariable()) {
			ResolvedType bound = scopeBindings.get(formal.asTypeVariable().qualifiedName());
			return bound == null || isDirectlyAssignableWithScope(bound, actual, scopeBindings, depth + 1);
		}
		if (formal.isWildcard()) {
			ResolvedWildcard formalWc = formal.asWildcard();
			if (formalWc.isBounded() && formalWc.isSuper()) {
				return isDirectlyAssignableWithScope(formalWc.getBoundedType(), actual, scopeBindings, depth + 1);
			}
			// Captured ? or ? extends B accepts only null (already handled above)
			return false;
		}
		if (isJavaLangObject(formal)) {
			return true;
		}
		if (formal.isPrimitive()) {
			return isSubtypeCompatible(actual, formal);
		}
		if (actual.isPrimitive()) {
			return formal.isReferenceType() && isBoxedSubtypeOf(actual.describe(), formal.asReferenceType());
		}
		if (formal.isArray() || actual.isArray()) {
			if (formal.isArray() && actual.isArray()) {
				ResolvedType fComp = formal.asArrayType().getComponentType();
				ResolvedType aComp = actual.asArrayType().getComponentType();
				if (fComp.isPrimitive() || aComp.isPrimitive()) {
					return fComp.describe().equals(aComp.describe());
				}
				return isDirectlyAssignableWithScope(fComp, aComp, scopeBindings, depth + 1);
			}
			if (actual.isArray() && formal.isReferenceType()) {
				String fq = formal.asReferenceType().getQualifiedName();
				return "java.lang.Object".equals(fq) || "java.lang.Cloneable".equals(fq)
						|| "java.io.Serializable".equals(fq);
			}
			return false;
		}
		if (actual.isTypeVariable()) {
			return true;
		}
		if (!formal.isReferenceType() || !actual.isReferenceType()) {
			return false;
		}
		ResolvedReferenceType formalRef = formal.asReferenceType();
		ResolvedReferenceType actualRef = actual.asReferenceType();
		if (isEnumType(actualRef)) {
			String fq = formalRef.getQualifiedName();
			if ("java.io.Serializable".equals(fq)) {
				return true;
			}
			if ("java.lang.Enum".equals(fq) || "java.lang.Comparable".equals(fq)) {
				List<Pair<ResolvedTypeParameterDeclaration, ResolvedType>> formalParams = formalRef
						.getTypeParametersMap();
				if (formalRef.isRawType() || formalParams.isEmpty()) {
					return true;
				}
				return isTypeArgDirectlyAssignableWithScope(formalParams.get(0).b, actualRef, scopeBindings, depth + 1);
			}
		}
		ResolvedReferenceType matching = findMatchingAncestor(actualRef, formalRef.getQualifiedName());
		if (matching == null) {
			return false;
		}
		if (formalRef.isRawType() || actualRef.isRawType() || matching.isRawType()) {
			return true;
		}
		List<Pair<ResolvedTypeParameterDeclaration, ResolvedType>> formalParams = formalRef.getTypeParametersMap();
		List<Pair<ResolvedTypeParameterDeclaration, ResolvedType>> actualParams = matching.getTypeParametersMap();
		if (formalParams.size() != actualParams.size()) {
			return true;
		}
		for (int i = 0; i < formalParams.size(); i++) {
			if (!isTypeArgDirectlyAssignableWithScope(formalParams.get(i).b, actualParams.get(i).b, scopeBindings,
					depth + 1)) {
				return false;
			}
		}
		return true;
	}

	private static boolean isTypeArgDirectlyAssignableWithScope(ResolvedType fArg, ResolvedType aArg,
			Map<String, ResolvedType> scopeBindings, int depth) {
		if (depth > 8) {
			return true;
		}
		if (fArg.isWildcard()) {
			ResolvedWildcard fWc = fArg.asWildcard();
			if (!fWc.isBounded()) {
				return true;
			}
			ResolvedType resolvedBound = substituteTypeVariable(fWc.getBoundedType(), scopeBindings);
			if (resolvedBound.isTypeVariable()) {
				return true;
			}
			if (fWc.isExtends()) {
				if (aArg.isWildcard()) {
					ResolvedWildcard aWc = aArg.asWildcard();
					return isJavaLangObject(resolvedBound)
							|| (aWc.isBounded() && aWc.isExtends() && isDirectlyAssignableWithScope(resolvedBound,
									aWc.getBoundedType(), scopeBindings, depth + 1));
				}
				return isDirectlyAssignableWithScope(resolvedBound, aArg, scopeBindings, depth + 1);
			}
			// ? super B
			if (aArg.isWildcard()) {
				ResolvedWildcard aWc = aArg.asWildcard();
				return aWc.isBounded() && aWc.isSuper()
						&& isScopedSubAssignableTo(resolvedBound, aWc.getBoundedType(), scopeBindings, depth + 1);
			}
			return isScopedSubAssignableTo(resolvedBound, aArg, scopeBindings, depth + 1);
		}
		return isSameTypeWithScope(fArg, aArg, scopeBindings, depth + 1);
	}

	private static boolean isScopedSubAssignableTo(ResolvedType scopedSub, ResolvedType targetSup,
			Map<String, ResolvedType> scopeBindings, int depth) {
		if (depth > 8) {
			return true;
		}
		ResolvedType sub = substituteTypeVariable(scopedSub, scopeBindings);
		if (sub.isTypeVariable() || targetSup.isTypeVariable()) {
			return true;
		}
		if (isJavaLangObject(targetSup)) {
			return true;
		}
		if (sub.isWildcard()) {
			ResolvedWildcard subWc = sub.asWildcard();
			if (subWc.isBounded() && subWc.isExtends()) {
				return isScopedSubAssignableTo(subWc.getBoundedType(), targetSup, scopeBindings, depth + 1);
			}
			return false;
		}
		if (sub.isArray() && targetSup.isArray()) {
			ResolvedType subComp = sub.asArrayType().getComponentType();
			ResolvedType supComp = targetSup.asArrayType().getComponentType();
			if (subComp.isPrimitive() || supComp.isPrimitive()) {
				return subComp.describe().equals(supComp.describe());
			}
			return isScopedSubAssignableTo(subComp, supComp, scopeBindings, depth + 1);
		}
		if (sub.isReferenceType() && targetSup.isReferenceType()) {
			ResolvedReferenceType subRef = sub.asReferenceType();
			ResolvedReferenceType supRef = targetSup.asReferenceType();
			if (isEnumType(subRef)) {
				String supQName = supRef.getQualifiedName();
				if ("java.io.Serializable".equals(supQName)) {
					return true;
				}
				if ("java.lang.Enum".equals(supQName) || "java.lang.Comparable".equals(supQName)) {
					List<Pair<ResolvedTypeParameterDeclaration, ResolvedType>> supParams = supRef
							.getTypeParametersMap();
					if (supRef.isRawType() || supParams.isEmpty()) {
						return true;
					}
					return isScopedSubTypeArgContained(subRef, supParams.get(0).b, scopeBindings, depth + 1);
				}
			}
			ResolvedReferenceType matching = findMatchingAncestor(subRef, supRef.getQualifiedName());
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
				if (!isScopedSubTypeArgContained(subParams.get(i).b, supParams.get(i).b, scopeBindings, depth + 1)) {
					return false;
				}
			}
			return true;
		}
		return isSubtypeCompatible(sub, targetSup);
	}

	private static boolean isScopedSubTypeArgContained(ResolvedType scopedSubArg, ResolvedType targetSupArg,
			Map<String, ResolvedType> scopeBindings, int depth) {
		if (depth > 8) {
			return true;
		}
		if (targetSupArg.isWildcard()) {
			ResolvedWildcard supWc = targetSupArg.asWildcard();
			if (!supWc.isBounded()) {
				return true;
			}
			if (supWc.isExtends()) {
				if (scopedSubArg.isWildcard()) {
					ResolvedWildcard subWc = scopedSubArg.asWildcard();
					return isJavaLangObject(supWc.getBoundedType())
							|| (subWc.isBounded() && subWc.isExtends() && isScopedSubAssignableTo(
									subWc.getBoundedType(), supWc.getBoundedType(), scopeBindings, depth + 1));
				}
				return isScopedSubAssignableTo(scopedSubArg, supWc.getBoundedType(), scopeBindings, depth + 1);
			}
			if (scopedSubArg.isWildcard()) {
				ResolvedWildcard subWc = scopedSubArg.asWildcard();
				return subWc.isBounded() && subWc.isSuper() && isDirectlyAssignableWithScope(subWc.getBoundedType(),
						supWc.getBoundedType(), scopeBindings, depth + 1);
			}
			return isDirectlyAssignableWithScope(scopedSubArg, supWc.getBoundedType(), scopeBindings, depth + 1);
		}
		return isSameTypeWithScope(scopedSubArg, targetSupArg, scopeBindings, depth + 1);
	}

	private static boolean isSameTypeWithScope(ResolvedType formalArg, ResolvedType actualArg,
			Map<String, ResolvedType> scopeBindings, int depth) {
		if (depth > 8) {
			return true;
		}
		ResolvedType resolvedFormal = substituteTypeVariable(formalArg, scopeBindings);
		if (resolvedFormal.isTypeVariable() || actualArg.isTypeVariable()) {
			return true;
		}
		if (resolvedFormal.isWildcard()) {
			// A type variable substituted to a wildcard represents a capture variable and
			// cannot match an invariant type argument.
			if (formalArg.isTypeVariable() || !actualArg.isWildcard()) {
				return false;
			}
			ResolvedWildcard fWc = resolvedFormal.asWildcard();
			ResolvedWildcard aWc = actualArg.asWildcard();
			if (!fWc.isBounded() && !aWc.isBounded()) {
				return true;
			}
			if (fWc.isBounded() && aWc.isBounded() && fWc.isExtends() == aWc.isExtends()
					&& fWc.isSuper() == aWc.isSuper()) {
				return isSameTypeWithScope(fWc.getBoundedType(), aWc.getBoundedType(), scopeBindings, depth + 1);
			}
			return false;
		}
		if (actualArg.isWildcard()) {
			return false;
		}
		if (resolvedFormal.isArray() && actualArg.isArray()) {
			return isSameTypeWithScope(resolvedFormal.asArrayType().getComponentType(),
					actualArg.asArrayType().getComponentType(), scopeBindings, depth + 1);
		}
		if (resolvedFormal.isReferenceType() && actualArg.isReferenceType()) {
			ResolvedReferenceType fRef = resolvedFormal.asReferenceType();
			ResolvedReferenceType aRef = actualArg.asReferenceType();
			if (!fRef.getQualifiedName().equals(aRef.getQualifiedName())) {
				return false;
			}
			if (fRef.isRawType() || aRef.isRawType()) {
				return fRef.isRawType() == aRef.isRawType();
			}
			List<Pair<ResolvedTypeParameterDeclaration, ResolvedType>> fParams = fRef.getTypeParametersMap();
			List<Pair<ResolvedTypeParameterDeclaration, ResolvedType>> aParams = aRef.getTypeParametersMap();
			if (fParams.size() != aParams.size()) {
				return false;
			}
			for (int i = 0; i < fParams.size(); i++) {
				if (!isSameTypeWithScope(fParams.get(i).b, aParams.get(i).b, scopeBindings, depth + 1)) {
					return false;
				}
			}
			return true;
		}
		return resolvedFormal.describe().equals(actualArg.describe());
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
			if (matchingAncestor == null || matchingAncestor.isRawType()
					|| matchingAncestor.getTypeParametersMap().isEmpty()) {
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
		int argCount = call.getArguments().size();
		for (int i = 0; i < argCount; i++) {
			Expression arg = call.getArgument(i);
			if (isNullLiteral(arg)) {
				continue;
			}
			ResolvedType formal = getFormalTypeForArg(decl, i, argCount, arg);
			if (formal != null && mentionsTypeVariable(formal, tpQName, 0)) {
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
			} else if (n instanceof CatchClause && varName.equals(((CatchClause) n).getParameter().getNameAsString())) {
				return true;
			}
			current = n.getParentNode();
		}
		return false;
	}

	static Optional<String> describeWithBindings(ResolvedType type, Map<String, ResolvedType> bindings) {
		return describeWithBindings(type, bindings, false);
	}

	static Optional<String> describeWithBindings(ResolvedType type, Map<String, ResolvedType> bindings,
			boolean allowWildcard) {
		return describeWithBindings(type, bindings, allowWildcard, false, 0);
	}

	private static Optional<String> describeWithBindings(ResolvedType type, Map<String, ResolvedType> bindings,
			boolean allowWildcard, boolean boxPrimitive, int depth) {
		if (depth > 8) {
			return Optional.empty();
		}
		if (type.isPrimitive()) {
			if (boxPrimitive) {
				return Optional.ofNullable(boxedQualifiedName(type.describe()));
			}
			return Optional.of(type.describe());
		}
		if (type.isArray()) {
			return describeWithBindings(type.asArrayType().getComponentType(), bindings, false, false, depth + 1)
					.map(s -> s + "[]");
		}
		if (type.isTypeVariable()) {
			ResolvedType bound = substituteTypeVariable(type, bindings);
			if (bound.isTypeVariable()) {
				return Optional.empty();
			}
			// Type variables can only be instantiated to reference types in Java.
			return describeWithBindings(bound, bindings, allowWildcard, true, depth + 1);
		}
		if (type.isWildcard()) {
			if (!allowWildcard) {
				return Optional.empty();
			}
			ResolvedWildcard wc = type.asWildcard();
			if (!wc.isBounded()) {
				return Optional.of("?");
			}
			Optional<String> boundDesc = describeWithBindings(wc.getBoundedType(), bindings, false, true, depth + 1);
			if (!boundDesc.isPresent()) {
				return Optional.empty();
			}
			String prefix = wc.isExtends() ? "? extends " : "? super ";
			return Optional.of(prefix + boundDesc.get());
		}
		if (type.isReferenceType()) {
			ResolvedReferenceType ref = type.asReferenceType();
			String qName = ref.getQualifiedName();
			if (isAnonymousOrLocalClassName(qName)) {
				return Optional.empty();
			}
			String sourceQName = qName.replace('$', '.');
			if (ref.isRawType() || ref.getTypeParametersMap().isEmpty()) {
				return Optional.of(sourceQName);
			}
			List<Pair<ResolvedTypeParameterDeclaration, ResolvedType>> typeParamsMap = ref.getTypeParametersMap();
			int ownTypeParamCount = ref.getTypeDeclaration().map(d -> d.getTypeParameters().size())
					.orElse(typeParamsMap.size());
			if (typeParamsMap.size() != ownTypeParamCount) {
				// Non-static inner class carrying enclosing type arguments cannot be rendered
				// as Outer.Inner<OuterArg, InnerArg>.
				return Optional.empty();
			}
			List<String> args = new ArrayList<>();
			for (Pair<ResolvedTypeParameterDeclaration, ResolvedType> param : typeParamsMap) {
				Optional<String> argDesc = describeWithBindings(param.b, bindings, true, true, depth + 1);
				if (!argDesc.isPresent()) {
					return Optional.empty();
				}
				args.add(argDesc.get());
			}
			return Optional.of(sourceQName + "<" + String.join(", ", args) + ">");
		}
		return Optional.empty();
	}

	static Map<String, ResolvedType> inferTypeVariablesFromArgs(MethodCallExpr callExpr,
			ResolvedMethodDeclaration decl) {
		Map<String, ResolvedType> bindings = new HashMap<>();
		Set<String> conflicts = new HashSet<>();
		int argCount = callExpr.getArguments().size();
		for (int i = 0; i < argCount; i++) {
			try {
				Expression arg = callExpr.getArgument(i);
				ResolvedType formal = getFormalTypeForArg(decl, i, argCount, arg);
				if (formal == null) {
					continue;
				}
				ResolvedType actual = arg.calculateResolvedType();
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
				if (actualWc.isBounded() && ((formalWc.isExtends() && actualWc.isExtends())
						|| (formalWc.isSuper() && actualWc.isSuper()))) {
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
			if (formalRef.isRawType() || actualRef.isRawType()) {
				return;
			}
			ResolvedReferenceType matchingActual = findMatchingAncestor(actualRef, formalRef.getQualifiedName());
			if (matchingActual == null) {
				String fq = formalRef.getQualifiedName();
				if (isEnumType(actualRef) && ("java.lang.Enum".equals(fq) || "java.lang.Comparable".equals(fq))
						&& formalRef.getTypeParametersMap().size() == 1) {
					matchTypeVariables(formalRef.getTypeParametersMap().get(0).b, actualRef, bindings, conflicts);
				}
				return;
			}
			if (matchingActual.isRawType()) {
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
		if (isBindSubtypeOf(existing, actual)) {
			bindings.put(qName, actual);
		} else if (!isBindSubtypeOf(actual, existing)) {
			// Incompatible heterogeneous arguments: fall back to wildcard return type
			conflicts.add(qName);
			bindings.remove(qName);
		}
	}

	private static boolean isBindSubtypeOf(ResolvedType sub, ResolvedType sup) {
		if (sub.isPrimitive() && sup.isPrimitive()) {
			return sub.describe().equals(sup.describe());
		}
		if (sub.isPrimitive() && sup.isReferenceType()) {
			return isBoxedSubtypeOf(sub.describe(), sup.asReferenceType());
		}
		if (sub.isReferenceType() && sup.isPrimitive()) {
			return false;
		}
		return isSubtypeOf(sub, sup);
	}

	static ResolvedType getFormalTypeForArg(ResolvedMethodDeclaration decl, int argIdx, int argCount, Expression arg) {
		int numParams = decl.getNumberOfParams();
		if (numParams == 0 || argIdx < 0) {
			return null;
		}
		if (argIdx >= numParams && !decl.getParam(numParams - 1).isVariadic()) {
			return null;
		}
		int paramIdx = Math.min(argIdx, numParams - 1);
		ResolvedType formal = decl.getParam(paramIdx).getType();
		if (decl.getParam(paramIdx).isVariadic() && formal.isArray()) {
			if (argIdx == numParams - 1 && argCount == numParams) {
				if (isNullLiteral(arg)) {
					return formal;
				}
				ResolvedType actual = tryResolveType(arg);
				if (actual != null && actual.isArray() && isSubtypeCompatible(actual, formal)) {
					return formal;
				}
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
		return getErasedReturnQualifiedName(ret, 0);
	}

	private static String getErasedReturnQualifiedName(ResolvedType ret, int depth) {
		if (depth > 8) {
			return "java.lang.Object";
		}
		if (ret.isReferenceType()) {
			return ret.asReferenceType().getQualifiedName();
		}
		if (ret.isTypeVariable()) {
			List<ResolvedTypeParameterDeclaration.Bound> bounds = ret.asTypeVariable().asTypeParameter().getBounds();
			if (!bounds.isEmpty()) {
				return getErasedReturnQualifiedName(bounds.get(0).getType(), depth + 1);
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
		return getErasableGenericFormalRawName(formal, 0);
	}

	private static String getErasableGenericFormalRawName(ResolvedType formal, int depth) {
		if (depth > 8) {
			return null;
		}
		String direct = getParameterizedFormalRawName(formal);
		if (direct != null) {
			return direct;
		}
		if (formal.isTypeVariable()) {
			List<ResolvedTypeParameterDeclaration.Bound> bounds = formal.asTypeVariable().asTypeParameter().getBounds();
			if (!bounds.isEmpty()) {
				return getErasableGenericFormalRawName(bounds.get(0).getType(), depth + 1);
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