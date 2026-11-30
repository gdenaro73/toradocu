package org.toradocu.generator;

import com.github.javaparser.StaticJavaParser;
import com.github.javaparser.ast.Node;
import com.github.javaparser.ast.body.MethodDeclaration;
import com.github.javaparser.ast.expr.ArrayAccessExpr;
import com.github.javaparser.ast.expr.BinaryExpr;
import com.github.javaparser.ast.expr.BinaryExpr.Operator;
import com.github.javaparser.ast.expr.DoubleLiteralExpr;
import com.github.javaparser.ast.expr.EnclosedExpr;
import com.github.javaparser.ast.expr.Expression;
import com.github.javaparser.ast.expr.NameExpr;
import com.github.javaparser.ast.expr.UnaryExpr;
import com.github.javaparser.ast.stmt.Statement;
import com.github.javaparser.ast.visitor.ModifierVisitor;

import static org.toradocu.Toradocu.configuration;

import java.lang.reflect.GenericArrayType;
import java.lang.reflect.Method;
import java.lang.reflect.Modifier;
import java.lang.reflect.ParameterizedType;
import java.lang.reflect.Type;
import java.lang.reflect.TypeVariable;
import java.lang.reflect.WildcardType;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.HashSet;
import java.util.List;
import java.util.Set;

import org.slf4j.Logger;
import org.slf4j.LoggerFactory;
import org.toradocu.conf.Configuration;
import org.toradocu.extractor.DocumentedExecutable;
import org.toradocu.extractor.DocumentedParameter;
import org.toradocu.util.Checks;

/**
 * Visitor that modifies the evaluator template (see method {@code visit}) to
 * generate an evaluator for a {@code ExecutableMember}.
 */
public class EvaluatorModifierVisitor extends ModifierVisitor<Object> {

	public static final String RECEIVEROBJECT_FIELD = "___INTERNAL__receiverObjectID__";
	public static final String ARGS_FIELD = "___INTERNAL__args__";
	public static final String RETVAL_FIELD = "___INTERNAL__retVal_";

	/** {@code Logger} for this class. */
	private static final Logger log = LoggerFactory.getLogger(EvaluatorModifierVisitor.class);

	public static class InstrumentationData {
		private final DocumentedExecutable method;
		private final String[] preconds;
		private final String[] excludingGuards;
		private final String[] postconds;
		private final boolean isThrows;
		private final boolean lookForPostCondViolation;

		InstrumentationData(DocumentedExecutable method, String[] preconds, String[] excludingGuards,
				String[] postconds, boolean isThrows, boolean lookForPostCondViolation) {
			Checks.nonNullParameter(method, "method");
			Checks.nonNullParameter(preconds, "preconds");
			Checks.nonNullParameter(postconds, "postconds");

			this.method = method;
			this.preconds = preconds;
			this.excludingGuards = excludingGuards != null ? excludingGuards : new String[0];
			this.postconds = postconds;
			this.isThrows = isThrows;
			this.lookForPostCondViolation = lookForPostCondViolation;
		}
	}

	/**
	 * Modifies the methods {@code populateCalculators} of the evaluator template,
	 * injecting the appropriate source code to get an evaluator for the method.
	 *
	 * @param methodDeclaration the method declaration of the method to visit
	 * @param data              the {@code InstrumentationData} for which to
	 *                          generate the evaluator
	 * @return the {@code methodDeclaration} modified as and when needed
	 * @throws NullPointerException if {@code methodDeclaration} or {@code data} is
	 *                              null
	 */
	@Override
	public Node visit(MethodDeclaration methodDeclaration, Object data) {
		Checks.nonNullParameter(methodDeclaration, "methodDeclaration");
		Checks.nonNullParameter(data, "data");
		if (!(data instanceof InstrumentationData)) {
			throw new ClassCastException("expecting data of type InstrumentationData");
		}
		InstrumentationData instrumentationData = (InstrumentationData) data;
		try {
			String methodName = methodDeclaration.getName().asString();
			if (methodName.equals("populateCalculators_preconds")) {
				addConditionDistanceCalculators(methodDeclaration, instrumentationData.method,
						instrumentationData.preconds, false, false);
				addConditionDistanceCalculators(methodDeclaration, instrumentationData.method,
						instrumentationData.excludingGuards, true, false);
			} else if (methodName.equals("populateCalculators_postconds") && instrumentationData.postconds.length > 0) {
				if (instrumentationData.isThrows) {
					addExceptionDistanceCalculator(methodDeclaration, instrumentationData.method,
							instrumentationData.postconds[0], instrumentationData.lookForPostCondViolation);
				} else {
					addConditionDistanceCalculators(methodDeclaration, instrumentationData.method,
							instrumentationData.postconds, instrumentationData.lookForPostCondViolation,
							instrumentationData.lookForPostCondViolation);
				}
			} else if (methodName.equals("test0") || methodName.equals("test1")) {
				// Set the correct input parameters for the newly created evaluator
				if (!Modifier.isStatic(instrumentationData.method.getExecutable().getModifiers())) {
					String type = "java.lang.Object";
					String name = "___receiver__object___";
					methodDeclaration.addParameter(type, name);
					Statement stmt = StaticJavaParser.parseStatement(RECEIVEROBJECT_FIELD + " = " + name + ";");
					methodDeclaration.getBody().ifPresent(blockStmt -> blockStmt.addStatement(0, stmt));
				}

				String allNames = "";
				int numArgs = instrumentationData.method.getParameters().size();
				for (int i = 0; i < numArgs; ++i) {
					String type = "java.lang.Object";
					String name = "___arg" + i + "__object___";
					methodDeclaration.addParameter(type, name);
					allNames += (allNames.isEmpty() ? "" : ", ") + name;
				}
				Statement stmt = StaticJavaParser.parseStatement(ARGS_FIELD + " = new Object[] {" + allNames + "};");
				methodDeclaration.getBody().ifPresent(blockStmt -> blockStmt.addStatement(0, stmt));
			} else if (methodName.equals("toString")) {
				Statement stmt = StaticJavaParser.parseStatement("s += \""
						+ (instrumentationData.preconds.length > 0 ? escapedQuotes(instrumentationData.preconds[0])
								: "true")
						+ " ---> "
						+ (instrumentationData.postconds.length > 0 ? escapedQuotes(instrumentationData.postconds[0])
								: "true")
						+ "\";");
				methodDeclaration.getBody().ifPresent(blockStmt -> blockStmt.addStatement(1, stmt));
			}
			return methodDeclaration;
		} catch (Exception e) {
			log.error("* Method " + configuration.getTargetClass() + "." + instrumentationData.method.getSignature()
					+ ": Issue while compiling spec into corresponding evaluator: " + "PRECONDS = "
					+ Arrays.toString(instrumentationData.preconds) + " --- " + "POSTCONDS = "
					+ Arrays.toString(instrumentationData.postconds), e);
			return methodDeclaration;
		}
	}

	private String escapedQuotes(String s) {
		if (s == null) {
			return "";
		}
		return s.replace("\\", "\\\\").replace("\"", "\\\"").replace("\r", "\\r").replace("\n", "\\n");
	}

	private void addExceptionDistanceCalculator(MethodDeclaration methodDeclaration, DocumentedExecutable spec,
			String exceptionCanonicalName, boolean lookForFailure) {
		String typeOfCalculator = lookForFailure ? "NegExceptionDistanceCalculator" : "ExceptionDistanceCalculator";
		String code = "algo.calculators.add(new " + typeOfCalculator + "() {\n"
				+ "    String exceptionCanonicalName()  {\n" + "        return \"" + exceptionCanonicalName + "\";\n"
				+ "    }\n" + "});\n";
		methodDeclaration.getBody()
				.ifPresent(blockStmt -> blockStmt.addStatement(1, StaticJavaParser.parseStatement(code)));
	}

	private void addConditionDistanceCalculators(MethodDeclaration methodDeclaration,
			DocumentedExecutable documentedExecutable, String[] conds, boolean aimToNotSatisfiedConds,
			boolean evaluateByDisjunction) {
		if (evaluateByDisjunction) {
			String code = "DistanceAlgo algo = computeDistanceWithDisjunctiveAlgo();";
			methodDeclaration.getBody().ifPresent(
					blockStmt -> blockStmt.replace(blockStmt.getStatement(0), StaticJavaParser.parseStatement(code)));
		}
		for (int i = 0; i < conds.length; ++i) {
			Expression condExpr = addCasting(StaticJavaParser.parseExpression(conds[i]), documentedExecutable);
			Expression condDistance = turnConditionToConditionDistance(condExpr.clone(), aimToNotSatisfiedConds);
			replacePlaceholders(condExpr);
			replacePlaceholders(condDistance);
			String typeOfCalculator = aimToNotSatisfiedConds ? "NegConditionDistanceCalculator"
					: "ConditionDistanceCalculator";
			String code = "algo.calculators.add(new " + typeOfCalculator + "() {\n" + "    boolean condition()  {\n"
					+ "        return " + condExpr + ";\n" + "    }\n" + "    double cdistance()  {\n"
					+ "        return " + condDistance + ";\n" + "    }\n" + "});\n";
			methodDeclaration.getBody()
					.ifPresent(blockStmt -> blockStmt.addStatement(1, StaticJavaParser.parseStatement(code)));
		}
	}

	private static void replacePlaceholders(Expression expr) {
		expr.findAll(NameExpr.class).forEach(name -> {
			String id = name.getNameAsString();
			if (id.equals(Configuration.RECEIVER) || id.equals("receiverObjectID")) {
				name.setName(RECEIVEROBJECT_FIELD);
			} else if (id.equals("args")) {
				name.setName(ARGS_FIELD);
			} else if (id.equals(Configuration.RETURN_VALUE) || id.equals("methodResultID")) {
				name.setName(RETVAL_FIELD);
			}
		});
	}

	private boolean isBooleanExpr(Expression expr) {
		while (expr.isEnclosedExpr()) {
			expr = expr.asEnclosedExpr().getInner();
		}
		if (expr.isBooleanLiteralExpr()) {
			return true;
		}
		if (expr.isUnaryExpr() && expr.asUnaryExpr().getOperator() == UnaryExpr.Operator.LOGICAL_COMPLEMENT) {
			return true;
		}
		if (expr.isBinaryExpr()) {
			BinaryExpr.Operator op = expr.asBinaryExpr().getOperator();
			return op == BinaryExpr.Operator.EQUALS || op == BinaryExpr.Operator.NOT_EQUALS
					|| op == BinaryExpr.Operator.LESS || op == BinaryExpr.Operator.LESS_EQUALS
					|| op == BinaryExpr.Operator.GREATER || op == BinaryExpr.Operator.GREATER_EQUALS
					|| op == BinaryExpr.Operator.AND || op == BinaryExpr.Operator.OR;
		}
		return false;
	}

	private static Expression guardedBooleanDistance(Expression cond, boolean negate) {
		Expression inner = cond;
		while (inner.isEnclosedExpr()) {
			inner = inner.asEnclosedExpr().getInner();
		}
		if (inner.isBooleanLiteralExpr()) {
			boolean satisfied = negate ? !inner.asBooleanLiteralExpr().getValue()
					: inner.asBooleanLiteralExpr().getValue();
			return new DoubleLiteralExpr(satisfied ? 0.0 : 1.0);
		}
		String condStr = negate ? "!(" + cond + ")" : "(" + cond + ")";
		return StaticJavaParser.parseExpression("((" + condStr + ") ? 0.0 : 1.0)");
	}

	private Expression turnConditionToConditionDistance(Expression cond, boolean negate) {
		if (cond.isEnclosedExpr()) {
			EnclosedExpr enclosed = cond.asEnclosedExpr();
			return new EnclosedExpr(turnConditionToConditionDistance(enclosed.getInner(), negate));
		} else if (cond.isUnaryExpr() && cond.asUnaryExpr().getOperator() == UnaryExpr.Operator.LOGICAL_COMPLEMENT) {
			return turnConditionToConditionDistance(cond.asUnaryExpr().getExpression(), !negate);
		} else if (cond.isBinaryExpr()) {
			BinaryExpr binaryCond = cond.asBinaryExpr();
			Expression left = binaryCond.getLeft();
			Expression right = binaryCond.getRight();
			Operator op = binaryCond.getOperator();

			// 1. Handle logical AND / OR operators
			if (op == Operator.AND || op == Operator.OR) {
				Expression turnedL = turnConditionToConditionDistance(left, negate);
				Expression turnedR = turnConditionToConditionDistance(right, negate);
				Operator turnedOp = op == Operator.AND ? (negate ? Operator.MULTIPLY : Operator.PLUS)
						: (negate ? Operator.PLUS : Operator.MULTIPLY);
				return new EnclosedExpr(new BinaryExpr(turnedL, turnedR, turnedOp));
			}

			// 2. Handle boolean literal comparisons (e.g., x == false)
			if (right.isBooleanLiteralExpr() && (op == Operator.EQUALS || op == Operator.NOT_EQUALS)) {
				boolean isFalse = !right.asBooleanLiteralExpr().getValue();
				boolean isEquals = (op == Operator.EQUALS);
				boolean newNegate = negate ^ isFalse ^ !isEquals;
				return turnConditionToConditionDistance(left, newNegate);
			} else if (left.isBooleanLiteralExpr() && (op == Operator.EQUALS || op == Operator.NOT_EQUALS)) {
				boolean isFalse = !left.asBooleanLiteralExpr().getValue();
				boolean isEquals = (op == Operator.EQUALS);
				boolean newNegate = negate ^ isFalse ^ !isEquals;
				return turnConditionToConditionDistance(right, newNegate);
			}

			// 3. Handle boolean-to-boolean comparison (e.g., (a == 0) == (b == 0))
			else if ((op == Operator.EQUALS || op == Operator.NOT_EQUALS)
					&& (isBooleanExpr(left) || isBooleanExpr(right))) {
				boolean isEquals = (op == Operator.EQUALS);
				boolean sameState = negate ? !isEquals : isEquals;

				Expression leftClone = left.clone();
				Expression rightClone = right.clone();
				Expression notLeft = new UnaryExpr(new EnclosedExpr(left.clone()),
						UnaryExpr.Operator.LOGICAL_COMPLEMENT);
				Expression notRight = new UnaryExpr(new EnclosedExpr(right.clone()),
						UnaryExpr.Operator.LOGICAL_COMPLEMENT);

				Expression term1, term2;
				if (sameState) {
					// (left && right) || (!left && !right)
					term1 = new BinaryExpr(leftClone, rightClone, Operator.AND);
					term2 = new BinaryExpr(notLeft, notRight, Operator.AND);
				} else {
					// (left && !right) || (!left && right)
					term1 = new BinaryExpr(leftClone, notRight, Operator.AND);
					term2 = new BinaryExpr(notLeft, rightClone, Operator.AND);
				}
				Expression equiv = new BinaryExpr(new EnclosedExpr(term1), new EnclosedExpr(term2), Operator.OR);
				return turnConditionToConditionDistance(equiv, false);
			}

			// 4. Handle bitwise boolean operators and numeric/reference comparisons
			else {
				if (op == Operator.BINARY_AND || op == Operator.BINARY_OR || op == Operator.XOR) {
					return guardedBooleanDistance(cond, negate);
				}
				if (op != Operator.EQUALS && op != Operator.NOT_EQUALS && op != Operator.GREATER
						&& op != Operator.GREATER_EQUALS && op != Operator.LESS && op != Operator.LESS_EQUALS) {
					throw new IllegalArgumentException(
							"Unsupported binary operator in condition distance: " + op + " in " + cond);
				}

				Operator turnedOp = op;
				if (negate) {
					switch (op) {
					case EQUALS:
						turnedOp = Operator.NOT_EQUALS;
						break;
					case NOT_EQUALS:
						turnedOp = Operator.EQUALS;
						break;
					case GREATER:
						turnedOp = Operator.LESS_EQUALS;
						break;
					case GREATER_EQUALS:
						turnedOp = Operator.LESS;
						break;
					case LESS:
						turnedOp = Operator.GREATER_EQUALS;
						break;
					case LESS_EQUALS:
						turnedOp = Operator.GREATER;
						break;
					default:
						break;
					}
				}

				boolean constantDistance = (turnedOp == Operator.NOT_EQUALS);
				if (!constantDistance && turnedOp == Operator.EQUALS) {
					// Check if == compares non-numeric values or references
					for (Expression e : Arrays.asList(left, right)) {
						while (e.isEnclosedExpr()) {
							e = e.asEnclosedExpr().getInner();
						}
						if (e.isNullLiteralExpr() || e.isFieldAccessExpr() || e.isStringLiteralExpr() || e.isClassExpr()
								|| e.isObjectCreationExpr() || e.isThisExpr() || e.isArrayCreationExpr()
								|| (e.isCastExpr() && !isNumericType(e.asCastExpr().getType()))) {
							constantDistance = true;
							break;
						}
					}
				}

				if (constantDistance) {
					String exprStr = "(" + left + ") " + turnedOp.asString() + " (" + right + ")";
					return StaticJavaParser.parseExpression("((" + exprStr + ") ? 0.0 : 1.0)");
				}

				String l = "((" + left + ") - 0.0)";
				String r = "((" + right + ") - 0.0)";
				switch (turnedOp) {
				case EQUALS:
					return StaticJavaParser.parseExpression(
							"((" + left + ") == (" + right + ") ? 0.0 : Math.abs(" + l + " - " + r + "))");
				case LESS:
					return StaticJavaParser.parseExpression(
							"((" + left + ") < (" + right + ") ? 0.0 : (" + l + " - " + r + ") + 1.0)");
				case LESS_EQUALS:
					return StaticJavaParser
							.parseExpression("((" + left + ") <= (" + right + ") ? 0.0 : (" + l + " - " + r + "))");
				case GREATER:
					return StaticJavaParser.parseExpression(
							"((" + left + ") > (" + right + ") ? 0.0 : (" + r + " - " + l + ") + 1.0)");
				case GREATER_EQUALS:
					return StaticJavaParser
							.parseExpression("((" + left + ") >= (" + right + ") ? 0.0 : (" + r + " - " + l + "))");
				default:
					return new DoubleLiteralExpr(1);
				}
			}
		} else {
			return guardedBooleanDistance(cond, negate);
		}
	}

	/**
	 * Add the appropriate cast to each mention of a method argument, return value,
	 * or target in a parsed Java boolean condition.
	 *
	 * @param condExpr the parsed Java boolean condition AST
	 * @param method   the method to which the condition belongs
	 * @return the condition AST with casted method arguments, return value, and
	 *         target
	 * @throws NullPointerException if {@code condExpr} or {@code method} is null
	 */
	private static Expression addCasting(Expression condExpr, DocumentedExecutable method) {
		Checks.nonNullParameter(condExpr, "condExpr");
		Checks.nonNullParameter(method, "method");

		Type[] genericParamTypes = null;
		if (method.getExecutable() != null) {
			Type[] candidate = method.getExecutable().getGenericParameterTypes();
			if (candidate.length == method.getParameters().size()) {
				genericParamTypes = candidate;
			}
		}

		List<String> paramTypes = new ArrayList<>();
		int index = 0;
		for (DocumentedParameter parameter : method.getParameters()) {
			if (genericParamTypes != null) {
				paramTypes.add(formatType(genericParamTypes[index]));
			} else {
				paramTypes.add(formatType(parameter.getType()));
			}
			index++;
		}

		// Cast args[i] via AST so string literals and field accesses (e.g.,
		// obj.args[0]) are untouched.
		for (ArrayAccessExpr aae : condExpr.findAll(ArrayAccessExpr.class)) {
			if (aae.getName().isNameExpr() && aae.getName().asNameExpr().getNameAsString().equals("args")
					&& aae.getIndex().isIntegerLiteralExpr()) {
				int argIndex = aae.getIndex().asIntegerLiteralExpr().asNumber().intValue();
				if (argIndex >= 0 && argIndex < paramTypes.size()) {
					Expression casted = StaticJavaParser
							.parseExpression("((" + paramTypes.get(argIndex) + ") args[" + argIndex + "])");
					if (aae == condExpr) {
						condExpr = casted;
					} else {
						aae.replace(casted);
					}
				}
			}
		}

		// Resolve return type (preserving generic arguments for methods).
		Type rawReturnType = null;
		if (method.getExecutable() instanceof Method) {
			rawReturnType = ((Method) method.getExecutable()).getGenericReturnType();
		} else if (method.getReturnType() != null) {
			rawReturnType = method.getReturnType().getType();
		}
		String returnType = rawReturnType != null ? formatType(rawReturnType) : "void";
		String receiverType = method.getDeclaringClass().getName().replace('$', '.');

		// Cast methodResultID and receiverObjectID via AST.
		for (NameExpr nameExpr : condExpr.findAll(NameExpr.class)) {
			String name = nameExpr.getNameAsString();
			Expression casted = null;
			if (!returnType.equals("void") && name.equals(Configuration.RETURN_VALUE)) {
				casted = StaticJavaParser.parseExpression("((" + returnType + ") " + Configuration.RETURN_VALUE + ")");
			} else if (name.equals(Configuration.RECEIVER)) {
				casted = StaticJavaParser.parseExpression("((" + receiverType + ") " + Configuration.RECEIVER + ")");
			}
			if (casted != null) {
				if (nameExpr == condExpr) {
					condExpr = casted;
				} else {
					nameExpr.replace(casted);
				}
			}
		}

		return condExpr;
	}

	private static String formatType(Type type) {
		return formatType(type, new HashSet<>());
	}

	/**
	 * Formats a reflect Type for casting in non-generic generated code. Replaces
	 * type variables (e.g., T, K) and wildcards (?) with java.lang.Object (or their
	 * upper bound) to avoid wildcard capture errors during compilation, while
	 * preserving concrete generic arguments and primitive types.
	 */
	private static String formatType(Type type, Set<TypeVariable<?>> visitedTypeVars) {
		if (type == null) {
			return "java.lang.Object";
		}

		if (type instanceof Class<?>) {
			Class<?> clazz = (Class<?>) type;
			if (clazz.isArray()) {
				return formatType(clazz.getComponentType(), visitedTypeVars) + "[]";
			}
			return clazz.getName().replace('$', '.');
		} else if (type instanceof ParameterizedType) {
			ParameterizedType pType = (ParameterizedType) type;
			String raw = formatType(pType.getRawType(), visitedTypeVars);
			Type[] args = pType.getActualTypeArguments();
			if (args == null || args.length == 0) {
				return raw;
			}
			StringBuilder sb = new StringBuilder(raw).append("<");
			for (int i = 0; i < args.length; i++) {
				if (i > 0) {
					sb.append(", ");
				}
				sb.append(formatType(args[i], visitedTypeVars));
			}
			sb.append(">");
			return sb.toString();
		} else if (type instanceof TypeVariable<?>) {
			TypeVariable<?> typeVar = (TypeVariable<?>) type;
			if (visitedTypeVars.contains(typeVar)) {
				return "java.lang.Object";
			}
			Set<TypeVariable<?>> newVisited = new HashSet<>(visitedTypeVars);
			newVisited.add(typeVar);
			Type[] bounds = typeVar.getBounds();
			if (bounds != null && bounds.length > 0 && bounds[0] != Object.class) {
				return formatType(bounds[0], newVisited);
			}
			return "java.lang.Object";
		} else if (type instanceof WildcardType) {
			WildcardType wType = (WildcardType) type;
			Type[] upperBounds = wType.getUpperBounds();
			if (upperBounds != null && upperBounds.length > 0 && upperBounds[0] != Object.class) {
				return formatType(upperBounds[0], visitedTypeVars);
			}
			return "java.lang.Object";
		} else if (type instanceof GenericArrayType) {
			GenericArrayType gType = (GenericArrayType) type;
			return formatType(gType.getGenericComponentType(), visitedTypeVars) + "[]";
		} else {
			return type.getTypeName().replace('$', '.');
		}
	}

	private static boolean isNumericType(com.github.javaparser.ast.type.Type type) {
		if (type.isPrimitiveType()) {
			return type.asPrimitiveType().getType() != com.github.javaparser.ast.type.PrimitiveType.Primitive.BOOLEAN;
		}
		String name = type.asString();
		switch (name) {
		case "Byte":
		case "java.lang.Byte":
		case "Short":
		case "java.lang.Short":
		case "Integer":
		case "java.lang.Integer":
		case "Long":
		case "java.lang.Long":
		case "Float":
		case "java.lang.Float":
		case "Double":
		case "java.lang.Double":
		case "Character":
		case "java.lang.Character":
			return true;
		default:
			return false;
		}
	}
}