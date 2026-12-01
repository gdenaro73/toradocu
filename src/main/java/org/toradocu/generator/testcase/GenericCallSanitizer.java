package org.toradocu.generator.testcase;

import java.util.ArrayList;
import java.util.Collections;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;

import com.github.javaparser.StaticJavaParser;
import com.github.javaparser.ast.CompilationUnit;
import com.github.javaparser.ast.Node;
import com.github.javaparser.ast.body.VariableDeclarator;
import com.github.javaparser.ast.expr.CastExpr;
import com.github.javaparser.ast.expr.Expression;
import com.github.javaparser.ast.expr.MethodCallExpr;
import com.github.javaparser.ast.type.ClassOrInterfaceType;
import com.github.javaparser.ast.type.Type;
import com.github.javaparser.resolution.declarations.ResolvedMethodDeclaration;
import com.github.javaparser.resolution.declarations.ResolvedTypeParameterDeclaration;
import com.github.javaparser.resolution.types.ResolvedReferenceType;
import com.github.javaparser.resolution.types.ResolvedType;
import com.github.javaparser.resolution.types.ResolvedWildcard;
import com.github.javaparser.utils.Pair;

/**
 * Erases conflicting generic or wildcard-cast arguments in method calls when
 * Java type inference cannot satisfy the coupled parameter/bound constraints,
 * and bridges any resulting erased return types when required by the call site.
 */
final class GenericCallSanitizer {

	private GenericCallSanitizer() {
	}

	private enum ConstraintVariance {
		COVARIANT, CONTRAVARIANT, INVARIANT
	}

	private static final class TypeBound {
		final ResolvedType type; // null represents implicit upper bound java.lang.Object (or unknown lower
									// bound)
		final boolean isCapture;
		final int captureId;

		private TypeBound(ResolvedType type, boolean isCapture, int captureId) {
			this.type = type;
			this.isCapture = isCapture;
			this.captureId = captureId;
		}

		static TypeBound concrete(ResolvedType type) {
			return new TypeBound(type, false, -1);
		}

		static TypeBound capture(ResolvedType boundType, int captureId) {
			return new TypeBound(boundType, true, captureId);
		}
	}

	/**
	 * Erases conflicting generic or wildcard-cast arguments of generic method calls
	 * to their raw formal parameter types (bridged via {@code (Object)}) when Java
	 * type inference cannot satisfy the coupled parameter/bound constraints (e.g.,
	 * {@code CollectionUtils.collect((Iterable<?>) ..., (Transformer<? super Object, ?>) ..., collection0)}).
	 */
	static void sanitize(CompilationUnit cu) {
		List<MethodCallExpr> calls = new ArrayList<>(cu.findAll(MethodCallExpr.class));
		Collections.reverse(calls); // bottom-up for nested calls

		for (MethodCallExpr call : calls) {
			if (call.getArguments().isEmpty()) {
				continue;
			}
			try {
				ResolvedMethodDeclaration decl = call.resolve();
				sanitizeResolvedGenericCall(call, decl);
			} catch (Exception e) {
				// Fallback if SymbolSolver itself rejects an uncompilable wildcard-cast call
				sanitizeUnresolvedWildcardCall(call);
			}
		}
	}

	private static void sanitizeResolvedGenericCall(MethodCallExpr call, ResolvedMethodDeclaration decl) {
		Map<String, ResolvedType> scopeBindings = Collections.emptyMap();
		if (call.getScope().isPresent()) {
			ResolvedType scopeType = AstTypeUtils.tryResolveType(call.getScope().get());
			if (scopeType != null && scopeType.isReferenceType()) {
				scopeBindings = AstTypeUtils.collectScopeTypeBindings(scopeType.asReferenceType());
			}
		}

		Map<String, ResolvedTypeParameterDeclaration> methodTypeParams = new HashMap<>();
		for (ResolvedTypeParameterDeclaration tp : decl.getTypeParameters()) {
			methodTypeParams.put(tp.getQualifiedName(), tp);
		}

		if (!methodTypeParams.isEmpty()) {
			Set<String> conflicting = findConflictingTypeParameters(call, decl, methodTypeParams, scopeBindings,
					Collections.emptySet());
			if (conflicting.isEmpty()) {
				return;
			}

			// Pass 1: erase parameterized-formal args mentioning a conflicting type param,
			// plus any wildcard-cast args on the failing call.
			Set<Integer> erasedIndices = new HashSet<>();
			int argCount = call.getArguments().size();
			for (int i = 0; i < argCount; i++) {
				Expression arg = call.getArgument(i);
				if (AstTypeUtils.isPolyArg(arg)) {
					continue;
				}
				ResolvedType formal = AstTypeUtils.getFormalTypeForArg(decl, i, argCount, arg);
				if (formal == null) {
					continue;
				}
				String rawQName = AstTypeUtils.getParameterizedFormalRawName(formal);
				if (rawQName == null) {
					continue;
				}
				if (AstTypeUtils.mentionsAnyTypeVariable(formal, conflicting, 0)
						|| AstTypeUtils.isWildcardCastArg(arg)) {
					call.setArgument(i, AstTypeUtils.wrapWithRawCast(arg, rawQName));
					erasedIndices.add(i);
				}
			}

			// Pass 2: if a conflict still remains (e.g., bare T vs R extends Collection<?
			// super T>),
			// also erase args whose formal type is a bounded generic type variable or
			// remaining generic formal.
			Set<String> remaining = erasedIndices.isEmpty() ? conflicting
					: findConflictingTypeParameters(call, decl, methodTypeParams, scopeBindings, erasedIndices);
			if (!remaining.isEmpty()) {
				for (int i = 0; i < argCount; i++) {
					if (erasedIndices.contains(i)) {
						continue;
					}
					Expression arg = call.getArgument(i);
					if (AstTypeUtils.isPolyArg(arg)) {
						continue;
					}
					ResolvedType formal = AstTypeUtils.getFormalTypeForArg(decl, i, argCount, arg);
					if (formal == null) {
						continue;
					}
					String rawQName = AstTypeUtils.getErasableGenericFormalRawName(formal);
					if (rawQName != null && (AstTypeUtils.mentionsAnyTypeVariable(formal, remaining, 0)
							|| AstTypeUtils.isWildcardCastArg(arg))) {
						call.setArgument(i, AstTypeUtils.wrapWithRawCast(arg, rawQName));
						erasedIndices.add(i);
					}
				}
			}

			if (!erasedIndices.isEmpty()) {
				ensureErasedReturnTypeCompatible(call, decl);
			}
			return;
		}

		// Non-generic method on a parameterized receiver (e.g.,
		// collection0.addAll((Collection<?>) other))
		if (!scopeBindings.isEmpty()) {
			boolean modified = false;
			int argCount = call.getArguments().size();
			for (int i = 0; i < argCount; i++) {
				Expression arg = call.getArgument(i);
				if (AstTypeUtils.isPolyArg(arg) || AstTypeUtils.isNullLiteral(arg)) {
					continue;
				}
				ResolvedType formal = AstTypeUtils.getFormalTypeForArg(decl, i, argCount, arg);
				if (formal == null) {
					continue;
				}
				String rawQName = AstTypeUtils.getParameterizedFormalRawName(formal);
				if (rawQName == null) {
					continue;
				}
				ResolvedType actual = AstTypeUtils.tryResolveType(arg);
				if (actual != null && !AstTypeUtils.isDirectlyAssignableWithScope(formal, actual, scopeBindings, 0)) {
					call.setArgument(i, AstTypeUtils.wrapWithRawCast(arg, rawQName));
					modified = true;
				}
			}
			if (modified) {
				ensureErasedReturnTypeCompatible(call, decl);
			}
		}
	}

	private static void sanitizeUnresolvedWildcardCall(MethodCallExpr call) {
		for (int i = 0; i < call.getArguments().size(); i++) {
			Expression arg = call.getArgument(i);
			if (!AstTypeUtils.hasUnboundedOrSuperWildcardCast(arg)) {
				continue;
			}
			Expression current = AstTypeUtils.unwrapEnclosed(arg);
			CastExpr cast = current.asCastExpr();
			ClassOrInterfaceType rawAstType = AstTypeUtils
					.stripTypeArguments(cast.getType().asClassOrInterfaceType().clone());
			Expression inner = AstTypeUtils.unwrapEnclosedAndObjectCasts(cast.getExpression());
			if (inner.isNullLiteralExpr()) {
				call.setArgument(i, new CastExpr(rawAstType, inner.clone()));
			} else {
				Expression wrappedInner = AstTypeUtils.parenthesizeForCast(inner);
				call.setArgument(i,
						new CastExpr(rawAstType, new CastExpr(StaticJavaParser.parseType("Object"), wrappedInner)));
			}
		}
	}

	private static Set<String> findConflictingTypeParameters(MethodCallExpr call, ResolvedMethodDeclaration decl,
			Map<String, ResolvedTypeParameterDeclaration> methodTypeParams, Map<String, ResolvedType> scopeBindings,
			Set<Integer> erasedArgIndices) {
		Map<String, List<TypeBound>> lowerBounds = new HashMap<>();
		Map<String, List<TypeBound>> upperBounds = new HashMap<>();
		for (String tpName : methodTypeParams.keySet()) {
			lowerBounds.put(tpName, new ArrayList<>());
			upperBounds.put(tpName, new ArrayList<>());
		}
		Set<String> directlyFailed = new HashSet<>();
		int[] captureCounter = { 0 };

		int argCount = call.getArguments().size();
		for (int i = 0; i < argCount; i++) {
			if (erasedArgIndices.contains(i)) {
				continue;
			}
			Expression arg = call.getArgument(i);
			if (AstTypeUtils.isPolyArg(arg) || AstTypeUtils.isNullLiteral(arg)) {
				continue;
			}
			ResolvedType formal = AstTypeUtils.getFormalTypeForArg(decl, i, argCount, arg);
			if (formal == null) {
				continue;
			}
			ResolvedType actual = AstTypeUtils.tryResolveType(arg);
			if (actual == null) {
				continue;
			}
			collectParamConstraints(formal, actual, ConstraintVariance.COVARIANT, methodTypeParams, scopeBindings,
					lowerBounds, upperBounds, directlyFailed, captureCounter, 0);
		}

		// Propagate declared type-parameter bounds (e.g., R extends Collection<? super
		// O>, T extends Comparable<? super T>)
		for (int iter = 0; iter < 4; iter++) {
			int beforeSize = countTotalBounds(lowerBounds) + countTotalBounds(upperBounds) + directlyFailed.size();
			for (ResolvedTypeParameterDeclaration tp : methodTypeParams.values()) {
				String tpName = tp.getQualifiedName();
				List<TypeBound> lows = new ArrayList<>(lowerBounds.get(tpName));
				if (lows.isEmpty()) {
					continue;
				}
				for (ResolvedTypeParameterDeclaration.Bound bound : tp.getBounds()) {
					ResolvedType boundType = bound.getType();
					if (AstTypeUtils.isJavaLangObject(boundType)) {
						continue;
					}
					for (TypeBound low : lows) {
						incorporateDeclaredBound(tpName, low, boundType, methodTypeParams, scopeBindings, lowerBounds,
								upperBounds, directlyFailed, captureCounter);
					}
				}
			}
			int afterSize = countTotalBounds(lowerBounds) + countTotalBounds(upperBounds) + directlyFailed.size();
			if (afterSize == beforeSize) {
				break;
			}
		}

		Set<String> conflicting = new HashSet<>(directlyFailed);
		for (String tpName : methodTypeParams.keySet()) {
			List<TypeBound> lows = lowerBounds.get(tpName);
			List<TypeBound> highs = upperBounds.get(tpName);
			for (TypeBound low : lows) {
				for (TypeBound high : highs) {
					if (!isBoundSatisfied(low, high)) {
						conflicting.add(tpName);
					}
				}
			}
		}
		return conflicting;
	}

	private static void incorporateDeclaredBound(String tpName, TypeBound low, ResolvedType boundType,
			Map<String, ResolvedTypeParameterDeclaration> methodTypeParams, Map<String, ResolvedType> scopeBindings,
			Map<String, List<TypeBound>> lowerBounds, Map<String, List<TypeBound>> upperBounds,
			Set<String> directlyFailed, int[] captureCounter) {
		if (low.type == null) {
			directlyFailed.add(tpName);
			return;
		}
		if (boundType.isReferenceType()) {
			ResolvedReferenceType boundRef = boundType.asReferenceType();
			if (low.type.isReferenceType()) {
				ResolvedReferenceType matching = AstTypeUtils.findMatchingAncestor(low.type.asReferenceType(),
						boundRef.getQualifiedName());
				if (matching == null) {
					directlyFailed.add(tpName);
				} else if (!matching.isRawType() && !boundRef.isRawType()) {
					collectReferenceTypeArgConstraints(boundRef, matching, methodTypeParams, scopeBindings, lowerBounds,
							upperBounds, directlyFailed, captureCounter, 0);
				}
			} else if (low.type.isPrimitive()) {
				if (!AstTypeUtils.isBoxedSubtypeOf(low.type.describe(), boundRef)) {
					directlyFailed.add(tpName);
				}
			} else if (low.type.isArray()) {
				String bq = boundRef.getQualifiedName();
				if (!"java.lang.Object".equals(bq) && !"java.lang.Cloneable".equals(bq)
						&& !"java.io.Serializable".equals(bq)) {
					directlyFailed.add(tpName);
				}
			}
		} else if (boundType.isTypeVariable()) {
			String boundVarName = boundType.asTypeVariable().qualifiedName();
			if (methodTypeParams.containsKey(boundVarName)) {
				addBoundIfAbsent(lowerBounds.get(boundVarName), low);
			}
		}
	}

	private static void collectParamConstraints(ResolvedType formal, ResolvedType actual, ConstraintVariance variance,
			Map<String, ResolvedTypeParameterDeclaration> methodTypeParams, Map<String, ResolvedType> scopeBindings,
			Map<String, List<TypeBound>> lowerBounds, Map<String, List<TypeBound>> upperBounds,
			Set<String> directlyFailed, int[] captureCounter, int depth) {
		if (depth > 8 || actual.isNull()) {
			return;
		}
		if (formal.isTypeVariable()) {
			String qName = formal.asTypeVariable().qualifiedName();
			if (methodTypeParams.containsKey(qName)) {
				if (variance == ConstraintVariance.COVARIANT) {
					if (actual.isWildcard()) {
						ResolvedWildcard wc = actual.asWildcard();
						ResolvedType capUpper = (wc.isBounded() && wc.isExtends()) ? wc.getBoundedType() : null;
						addBoundIfAbsent(lowerBounds.get(qName), TypeBound.capture(capUpper, captureCounter[0]++));
					} else {
						addBoundIfAbsent(lowerBounds.get(qName), TypeBound.concrete(actual));
					}
				} else if (variance == ConstraintVariance.CONTRAVARIANT) {
					if (actual.isWildcard()) {
						ResolvedWildcard wc = actual.asWildcard();
						if (wc.isBounded() && wc.isSuper()) {
							addBoundIfAbsent(upperBounds.get(qName), TypeBound.concrete(wc.getBoundedType()));
						} else {
							addBoundIfAbsent(upperBounds.get(qName), TypeBound.capture(null, captureCounter[0]++));
						}
					} else {
						addBoundIfAbsent(upperBounds.get(qName), TypeBound.concrete(actual));
					}
				} else {
					if (actual.isWildcard()) {
						ResolvedWildcard wc = actual.asWildcard();
						ResolvedType capUpper = (wc.isBounded() && wc.isExtends()) ? wc.getBoundedType() : null;
						TypeBound cap = TypeBound.capture(capUpper, captureCounter[0]++);
						addBoundIfAbsent(lowerBounds.get(qName), cap);
						addBoundIfAbsent(upperBounds.get(qName), cap);
					} else {
						TypeBound concrete = TypeBound.concrete(actual);
						addBoundIfAbsent(lowerBounds.get(qName), concrete);
						addBoundIfAbsent(upperBounds.get(qName), concrete);
					}
				}
			} else if (scopeBindings.containsKey(qName)) {
				collectParamConstraints(scopeBindings.get(qName), actual, variance, methodTypeParams, scopeBindings,
						lowerBounds, upperBounds, directlyFailed, captureCounter, depth + 1);
			}
			return;
		}
		if (formal.isWildcard()) {
			ResolvedWildcard formalWc = formal.asWildcard();
			if (!formalWc.isBounded()) {
				return;
			}
			ConstraintVariance nextVariance = formalWc.isExtends() ? ConstraintVariance.COVARIANT
					: ConstraintVariance.CONTRAVARIANT;
			collectParamConstraints(formalWc.getBoundedType(), actual, nextVariance, methodTypeParams, scopeBindings,
					lowerBounds, upperBounds, directlyFailed, captureCounter, depth + 1);
			return;
		}
		if (formal.isArray() && actual.isArray()) {
			collectParamConstraints(formal.asArrayType().getComponentType(), actual.asArrayType().getComponentType(),
					variance, methodTypeParams, scopeBindings, lowerBounds, upperBounds, directlyFailed, captureCounter,
					depth + 1);
			return;
		}
		if (formal.isReferenceType() && actual.isReferenceType()) {
			ResolvedReferenceType formalRef = formal.asReferenceType();
			ResolvedReferenceType actualRef = actual.asReferenceType();
			if (formalRef.isRawType() || actualRef.isRawType()) {
				return;
			}
			ResolvedReferenceType matching = AstTypeUtils.findMatchingAncestor(actualRef, formalRef.getQualifiedName());
			if (matching == null || matching.isRawType()) {
				return;
			}
			collectReferenceTypeArgConstraints(formalRef, matching, methodTypeParams, scopeBindings, lowerBounds,
					upperBounds, directlyFailed, captureCounter, depth + 1);
		}
	}

	private static void collectReferenceTypeArgConstraints(ResolvedReferenceType formalRef,
			ResolvedReferenceType matchingActual, Map<String, ResolvedTypeParameterDeclaration> methodTypeParams,
			Map<String, ResolvedType> scopeBindings, Map<String, List<TypeBound>> lowerBounds,
			Map<String, List<TypeBound>> upperBounds, Set<String> directlyFailed, int[] captureCounter, int depth) {
		List<Pair<ResolvedTypeParameterDeclaration, ResolvedType>> formalParams = formalRef.getTypeParametersMap();
		List<Pair<ResolvedTypeParameterDeclaration, ResolvedType>> actualParams = matchingActual.getTypeParametersMap();
		if (formalParams.size() != actualParams.size()) {
			return;
		}
		for (int i = 0; i < formalParams.size(); i++) {
			ResolvedType fArg = formalParams.get(i).b;
			ResolvedType aArg = actualParams.get(i).b;
			ConstraintVariance argVariance = fArg.isWildcard() ? ConstraintVariance.COVARIANT
					: ConstraintVariance.INVARIANT;
			collectParamConstraints(fArg, aArg, argVariance, methodTypeParams, scopeBindings, lowerBounds, upperBounds,
					directlyFailed, captureCounter, depth + 1);
		}
	}

	private static void addBoundIfAbsent(List<TypeBound> bounds, TypeBound candidate) {
		for (TypeBound existing : bounds) {
			if (existing.isCapture != candidate.isCapture) {
				continue;
			}
			if (existing.isCapture) {
				if (existing.captureId == candidate.captureId) {
					return;
				}
			} else if (existing.type != null && candidate.type != null
					&& existing.type.describe().equals(candidate.type.describe())) {
				return;
			}
		}
		bounds.add(candidate);
	}

	private static int countTotalBounds(Map<String, List<TypeBound>> map) {
		int total = 0;
		for (List<TypeBound> list : map.values()) {
			total += list.size();
		}
		return total;
	}

	private static boolean isBoundSatisfied(TypeBound low, TypeBound high) {
		if (low.isCapture && high.isCapture && low.captureId == high.captureId) {
			return true;
		}
		if (high.isCapture || high.type == null) {
			return false;
		}
		if (low.type == null) {
			return AstTypeUtils.isJavaLangObject(high.type);
		}
		return AstTypeUtils.isSubtypeCompatible(low.type, high.type);
	}

	/**
	 * When raw-casting an argument triggers unchecked conversion (JLS 18.5.2), the
	 * call's return type erases (e.g., {@code R extends Collection<? super O>}
	 * erases to {@code Collection}). If the call initializes or assigns to a
	 * narrower type (e.g., {@code ArrayList<Foo>}), bridge it with an explicit
	 * cast.
	 */
	private static void ensureErasedReturnTypeCompatible(MethodCallExpr call, ResolvedMethodDeclaration decl) {
		ResolvedType ret = decl.getReturnType();
		if (ret.isVoid() || ret.isPrimitive()) {
			return;
		}
		String erasedRetQName = AstTypeUtils.getErasedReturnQualifiedName(ret);
		if (erasedRetQName == null) {
			return;
		}

		Expression expr = AstTypeUtils.outermostEnclosed(call);
		if (!expr.getParentNode().isPresent()) {
			return;
		}
		Node parent = expr.getParentNode().get();
		if (parent instanceof CastExpr) {
			return;
		}

		Type targetAstType = null;
		ResolvedType targetResolved = null;
		if (parent instanceof VariableDeclarator) {
			VariableDeclarator var = (VariableDeclarator) parent;
			if (var.getInitializer().isPresent() && var.getInitializer().get() == expr) {
				targetAstType = var.getType();
				try {
					targetResolved = targetAstType.resolve();
				} catch (Exception ignored) {
				}
			}
		} else if (parent instanceof Expression && ((Expression) parent).isAssignExpr()
				&& ((Expression) parent).asAssignExpr().getValue() == expr) {
			targetResolved = AstTypeUtils.tryResolveType(((Expression) parent).asAssignExpr().getTarget());
			if (targetResolved != null && AstTypeUtils.isDenotableConcreteType(targetResolved, true)) {
				try {
					targetAstType = StaticJavaParser.parseType(targetResolved.describe());
				} catch (Exception ignored) {
				}
			}
		}

		if (targetAstType == null || targetAstType.isPrimitiveType() || AstTypeUtils.isObjectType(targetAstType)) {
			return;
		}
		if (targetResolved != null && targetResolved.isReferenceType()) {
			String targetQName = targetResolved.asReferenceType().getQualifiedName();
			if (erasedRetQName.equals(targetQName) || "java.lang.Object".equals(targetQName)) {
				return;
			}
			// Check if the erased return type is already a raw subtype of targetQName
			ResolvedType erasedRef = ret.isReferenceType() ? ret
					: (ret.isTypeVariable() && !ret.asTypeVariable().asTypeParameter().getBounds().isEmpty()
							? ret.asTypeVariable().asTypeParameter().getBounds().get(0).getType()
							: null);
			if (erasedRef != null && erasedRef.isReferenceType()
					&& AstTypeUtils.findMatchingAncestor(erasedRef.asReferenceType(), targetQName) != null) {
				return;
			}
		}

		CastExpr bridged = new CastExpr(targetAstType.clone(),
				new CastExpr(StaticJavaParser.parseType("Object"), call.clone()));
		call.replace(bridged);
	}
}