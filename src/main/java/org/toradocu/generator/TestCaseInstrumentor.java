package org.toradocu.generator;

import static org.toradocu.Toradocu.configuration;

import java.io.File;
import java.io.FileNotFoundException;
import java.io.FileOutputStream;
import java.io.IOException;
import java.lang.reflect.Type;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import java.util.Optional;

import org.slf4j.Logger;
import org.slf4j.LoggerFactory;
import org.toradocu.extractor.Comment;
import org.toradocu.extractor.DocumentedExecutable;
import org.toradocu.translator.Matcher;
import org.toradocu.translator.Parser;
import org.toradocu.translator.PropositionSeries;
import org.toradocu.translator.Matcher.WordType;

import com.github.javaparser.StaticJavaParser;
import com.github.javaparser.ast.CompilationUnit;
import com.github.javaparser.ast.NodeList;
import com.github.javaparser.ast.body.MethodDeclaration;
import com.github.javaparser.ast.body.Parameter;
import com.github.javaparser.ast.expr.Expression;
import com.github.javaparser.ast.stmt.BlockStmt;
import com.github.javaparser.ast.stmt.CatchClause;
import com.github.javaparser.ast.stmt.ExpressionStmt;
import com.github.javaparser.ast.stmt.Statement;
import com.github.javaparser.ast.stmt.TryStmt;
import com.github.javaparser.ast.visitor.VoidVisitor;
import com.github.javaparser.resolution.UnsolvedSymbolException;
import com.github.javaparser.symbolsolver.JavaSymbolSolver;
import com.github.javaparser.symbolsolver.resolution.typesolvers.CombinedTypeSolver;
import com.github.javaparser.symbolsolver.resolution.typesolvers.JarTypeSolver;
import com.github.javaparser.symbolsolver.resolution.typesolvers.JavaParserTypeSolver;
import com.github.javaparser.symbolsolver.resolution.typesolvers.ReflectionTypeSolver;

import edu.stanford.nlp.semgraph.SemanticGraph;
import randoop.condition.specification.OperationSpecification;
import randoop.condition.specification.PostSpecification;
import randoop.condition.specification.PreSpecification;
import randoop.condition.specification.Specification;
import randoop.condition.specification.ThrowsSpecification;

public class TestCaseInstrumentor {
	/** {@code Logger} for this class. */
	private static final Logger log = LoggerFactory.getLogger(TestCaseInstrumentor.class);

	public static void enrichTestWithOracle(Path testsDir, String testName, DocumentedExecutable targetMethod,
			Specification spec, Map<DocumentedExecutable, OperationSpecification> allSpecs) {
		final Path testCaseAbsPath = testsDir.resolve(testName.replace('.', File.separatorChar) + ".java");
		File currentTestCase = new File(testCaseAbsPath.toUri());
		if (!currentTestCase.exists()) {
			return; // nothing to do, since EvoSuite failed to generate this test case
		}

		CombinedTypeSolver combinedTypeSolver = new CombinedTypeSolver();
		combinedTypeSolver.add(new JavaParserTypeSolver(configuration.sourceDir));
		combinedTypeSolver.add(new ReflectionTypeSolver());
		try {
			combinedTypeSolver.add(new JarTypeSolver(configuration.getEvoSuiteJar()));
		} catch (IOException e) {
			log.error("Wrong path to Evosuite lib.", e);
		}
		JavaSymbolSolver symbolSolver = new JavaSymbolSolver(combinedTypeSolver);
		StaticJavaParser.getConfiguration().setSymbolResolver(symbolSolver);
		CompilationUnit cu = null;
		try {
			cu = StaticJavaParser.parse(currentTestCase);
		} catch (FileNotFoundException e) {
			log.error("Test case not found while trying to parse it.", e);
		}

		// Create test case without oracle instrumentation
		/*
		 * String tcPath = currentTestCase.toString(); String tcPathNew =
		 * tcPath.substring(0,tcPath.lastIndexOf(".java"))+"_no_oracle.java";
		 * Optional<ClassOrInterfaceDeclaration> clax =
		 * cu.findFirst(ClassOrInterfaceDeclaration.class, c->true); String
		 * originalClaxName = clax.get().getNameAsString();
		 * clax.get().setName(originalClaxName+"_no_oracle"); try (FileOutputStream
		 * output = new FileOutputStream(tcPathNew)) {
		 * output.write(cu.toString().getBytes()); } catch (IOException e) {
		 * log.error("Error while duplicating original test case to file: " +
		 * currentTestCase, e); } clax.get().setName(originalClaxName);
		 */

		// In any case: throw an exception if a failure-driven test case completed
		// without pinpointing any failure.
		if (testName.endsWith("failure_Test")) {
			List<MethodDeclaration> methodDecls = cu.findAll(com.github.javaparser.ast.body.MethodDeclaration.class,
					c -> true);
			for (MethodDeclaration m : methodDecls) {
				if (m.getBody().isPresent()) {
					m.getBody().get().addStatement(StaticJavaParser.parseStatement(
							"if (true) throw new RuntimeException(\"Failure-driven test case completed without pinpointing any failure. This should not happen. Please check\");"));
				}
			}
		}

		String targetMethodName = targetMethod.getName().substring(targetMethod.getName().lastIndexOf('.') + 1);

		List<MethodDeclaration> methodDeclarations = cu.findAll(com.github.javaparser.ast.body.MethodDeclaration.class,
				c -> true);
		for (MethodDeclaration m : methodDeclarations) {
			String testMethodName = "test";
			testMethodName += capitalizeFirstChar(targetMethodName);
			testMethodName += "_";
			if (spec instanceof ThrowsSpecification) {
				ThrowsSpecification throwsSpec = (ThrowsSpecification) spec;
				String excName = throwsSpec.getExceptionTypeName();
				testMethodName += excName.substring(excName.lastIndexOf('.') + 1);
				String guardText = spec.getGuard().getDescription();
				testMethodName += "_";
				testMethodName += extractTextForTestName(guardText, targetMethod);
			} else if (spec instanceof PostSpecification) {
				PostSpecification postSpec = (PostSpecification) spec;
				String propertyText = postSpec.getProperty().getDescription();
				testMethodName += extractTextForTestName(propertyText, targetMethod);
				/*
				 * String resultText = propertyText.indexOf("if") >= 0 ?
				 * propertyText.substring(0, propertyText.indexOf("if")) : propertyText;
				 * testMethodName += extractTextForTestName(resultText, targetMethod); String
				 * guardText = propertyText.indexOf("if") >= 0 ?
				 * propertyText.substring(propertyText.indexOf("if")) : null; if (guardText !=
				 * null) { testMethodName += "_"; testMethodName +=
				 * extractTextForTestName(guardText, targetMethod); }
				 */
			}
			m.setName(testMethodName);
		}

		List<ExpressionStmt> callsToTargetMethodTest = new ArrayList<ExpressionStmt>();
		SupportStructure ss = new SupportStructure(targetMethod, callsToTargetMethodTest);
		VoidVisitor<SupportStructure> visitor = new IdentifyCallsToEnrichVisitor();
		visitor.visit(cu, ss);
		List<ExpressionStmt> callsToTargetMethod = ss.getTargetCallsList();

		if (callsToTargetMethod.isEmpty()) {
			TestGeneratorSummaryData._I().incTestCasesWithoutTargetMehtod();
			List<ExpressionStmt> check = cu.findAll(ExpressionStmt.class,
					c -> c.getExpression().isVariableDeclarationExpr()
							&& c.getExpression().asVariableDeclarationExpr().getVariable(0).getInitializer().isPresent()
							&& (c.getExpression().asVariableDeclarationExpr().getVariable(0).getInitializer().get()
									.isObjectCreationExpr()
									|| c.getExpression().asVariableDeclarationExpr().getVariable(0).getInitializer()
											.get().isMethodCallExpr()));
			log.error("Test " + testName.replace('.', File.separatorChar) + ".java does not contains the target method "
					+ targetMethod.getSignature() + ", which is needed for the spec: " + spec);
			log.error("* Methods found in var declarations: " + check.toString());
			for (ExpressionStmt c : check) {
				log.error("** " + c.getExpression().asVariableDeclarationExpr().getVariable(0).getInitializer().get());
			}
			check = cu.findAll(ExpressionStmt.class,
					c -> c.getExpression().isAssignExpr()
							&& (c.getExpression().asAssignExpr().getValue().isObjectCreationExpr()
									|| c.getExpression().asAssignExpr().getValue().isMethodCallExpr()));
			log.error("* Methods found in var assignments: " + check.toString());
			for (ExpressionStmt c : check) {
				log.error("** " + c.getExpression().asAssignExpr().getValue());
			}
			check = cu.findAll(ExpressionStmt.class,
					c -> c.getExpression().isObjectCreationExpr() || c.getExpression().isMethodCallExpr());
			log.error("* Methods found in other statements " + check.toString());
			for (ExpressionStmt c : check) {
				log.error("** " + c.getExpression());
			}

			List<MethodDeclaration> methodDecls = cu.findAll(com.github.javaparser.ast.body.MethodDeclaration.class,
					c -> true);
			for (MethodDeclaration m : methodDecls) {
				if (m.getBody().isPresent()) {
					m.getBody().get().addStatement(StaticJavaParser
							.parseStatement("boolean ___WANT_TO_HIGHLIGHT_NOTARGETMETHOD_TEST_CASES__ = false;"));
					m.getBody().get().addStatement(StaticJavaParser.parseStatement(
							"if (___WANT_TO_HIGHLIGHT_NOTARGETMETHOD_TEST_CASES__) throw new RuntimeException(\"Failure-driven test case completed without pinpointing any failure. This should not happen. Please check\");"));
				}
			}
		} else {
			// Call for which we shall add the oracle
			ExpressionStmt targetCall = callsToTargetMethod.get(callsToTargetMethod.size() - 1);
			targetCall.setLineComment("** Automatically generated test oracle is: " + spec.getDescription()
					+ ", with guard: " + spec.getGuard());

			// Identify whether targetCall is inside an existing try-catch block from
			// EvoSuite
			Optional<TryStmt> existingTryOpt = targetCall.findAncestor(TryStmt.class);
			Statement statementToReplace = existingTryOpt.isPresent() ? existingTryOpt.get() : targetCall;
			NodeList<Statement> insertionPoint = ((BlockStmt) statementToReplace.getParentNode().get()).getStatements();

			// Add assumptions (preconditions and oracle guard) before statementToReplace
			addAssumeClause(spec, statementToReplace, targetCall, insertionPoint, targetMethodName);
			for (PreSpecification precond : allSpecs.get(targetMethod).getPreSpecifications()) {
				addAssumeClause(precond, statementToReplace, targetCall, insertionPoint, targetMethodName);
			}

			if (spec instanceof PostSpecification) {
				// Fail the test if an unexpected exception is caught during postcondition
				// checking
				List<CatchClause> originalCatches = cu.findAll(CatchClause.class, c -> true);
				for (CatchClause cc : originalCatches) {
					cc.getBody().addStatement(StaticJavaParser.parseStatement("org.junit.Assert.fail();"));
				}

				addAssertClause((PostSpecification) spec, targetCall, insertionPoint, targetMethodName,
						targetMethod.getReturnType().getType(), false);
			} else if (spec instanceof ThrowsSpecification) {
				String exceptionName = ((ThrowsSpecification) spec).getExceptionTypeName();

				// 1. Build Inner Try-Catch for expected exception
				TryStmt innerTry = new TryStmt();
				BlockStmt innerBlock = new BlockStmt();
				innerBlock.addStatement(targetCall.clone());

				Statement failStmt = StaticJavaParser.parseStatement("org.junit.Assert.fail();");
				failStmt.setLineComment("** Oracle postcondition: " + spec.getDescription());
				innerBlock.addStatement(failStmt);
				innerTry.setTryBlock(innerBlock);

				CatchClause innerCatch = new CatchClause();
				innerCatch.setParameter(new Parameter(StaticJavaParser.parseType(exceptionName),
						StaticJavaParser.parseSimpleName("_e__")));
				innerCatch.setBody(new BlockStmt());
				innerTry.setCatchClauses(new NodeList<>(innerCatch));

				// 2. Build Outer Try-Catch catching any unexpected Throwable
				TryStmt outerTry = new TryStmt();
				BlockStmt outerBlock = new BlockStmt();
				outerBlock.addStatement(innerTry);
				outerTry.setTryBlock(outerBlock);

				CatchClause outerCatch = new CatchClause();
				outerCatch.setParameter(new Parameter(StaticJavaParser.parseType("Throwable"),
						StaticJavaParser.parseSimpleName("_t__")));

				BlockStmt outerCatchBody = new BlockStmt();
				outerCatchBody.addStatement(StaticJavaParser
						.parseStatement("if (_t__ instanceof AssertionError) throw (AssertionError) _t__;"));
				outerCatchBody.addStatement(StaticJavaParser.parseStatement("org.junit.Assert.fail();"));
				outerCatch.setBody(outerCatchBody);

				outerTry.setCatchClauses(new NodeList<>(outerCatch));

				// Replace statementToReplace (either existingTry or targetCall) with outerTry
				insertionPoint.addBefore(outerTry, statementToReplace);
				insertionPoint.remove(statementToReplace);
			} else {
				throw new RuntimeException(
						"Spec of unexpected type " + spec.getClass().getName() + ": " + spec.getDescription());
			}
		}

		// write out the enriched test case
		try (FileOutputStream output = new FileOutputStream(currentTestCase)) {
			output.write(cu.toString().getBytes());
		} catch (IOException e) {
			log.error("Error while writing the enriched test case to file: " + currentTestCase, e);
		}

	}

	private static String extractTextForTestName(String description, DocumentedExecutable method) {
		String text = "";
		List<PropositionSeries> props = Parser.parse(new Comment(description), method);
		for (PropositionSeries p : props) {
			SemanticGraph sg = p.getSemanticGraph();
			List<String> words = Matcher.relevantWords(sg.vertexListSorted(), WordType.NN, WordType.WP, WordType.JJ,
					WordType.PR, WordType.FW, WordType.SYM, WordType.VB, WordType.CC, WordType.IN, WordType.TO,
					WordType.EX, WordType.RB, WordType.WRB);
			for (String w : words) {
				text += capitalizeFirstChar(w);
			}
		}
		text = text.replaceAll("[^A-Za-z_$0-9]", "");
		return text;
	}

	private static String capitalizeFirstChar(String string) {
		return string.substring(0, 1).toUpperCase() + string.substring(1);
	}

	private static void addAssertClause(PostSpecification postCond, ExpressionStmt targetCall,
			NodeList<Statement> unusedInsertionPoint, String targetMethodName, Type targetMethodReturnType,
			boolean isGeneralPostCond) {
		Statement targetCallToConsider = targetCall;
		String postCondCondition = postCond.getProperty().getConditionText();
		String oracle = null;
		String comment = null;
		if (postCondCondition != null && !postCondCondition.isEmpty()) {
			oracle = replaceFormalParamsWithActualValues(postCondCondition, targetCall);
			comment = "** Postcondition on which " + (isGeneralPostCond ? "" : "the oracle of ") + "method "
					+ targetMethodName + " depends: " + postCondCondition;
		} else {
			/*
			 * This test case was searched even if the postCond was not explicitly modelled.
			 * Thus, we must manually set the post condition in the test case.
			 */
			BlockStmt currentBlock = (BlockStmt) targetCall.getParentNode().get();
			Statement checkpointStmt = StaticJavaParser.parseStatement("if (true) throw new RuntimeException();");
			checkpointStmt.setLineComment("Checkpoint as memento of manually adding the assertion");
			currentBlock.getStatements().addBefore(checkpointStmt, targetCall);
			oracle = "\"PLEASE_ADD_RIGHT_CONDITIONS_HERE\".equals(\"\")";
			comment = "** Toradocu failed to model the postcondition of this oracle, add assertion manually below: "
					+ postCond.getProperty().getDescription();
		}

		if (oracle.contains("_methodResult__")) {
			// targetCall has a return value which is currently not assigned to any variable
			// in the test case
			String targetMethodReturnTypeName = targetMethodReturnType.getTypeName();

			// Manage parametric returned type
			String rawTypeName = targetMethodReturnTypeName.replaceAll("\\[\\]", "");
			if (rawTypeName.matches("[A-Z]+")) {
				Expression exp = targetCall.getExpression();
				if (exp.isMethodCallExpr()) {
					try {
						targetMethodReturnTypeName = exp.asMethodCallExpr().resolve().getReturnType().erasure()
								.describe();
					} catch (UnsolvedSymbolException e) {
						log.warn(
								"Failure in symbol solving to determine actually returned parametric type. Object will be used as a fallback.");
						targetMethodReturnTypeName = targetMethodReturnType.getTypeName().replaceAll("[A-Z]+",
								"Object");
					}
				} else {
					log.error("A constructor should not return any value. Error in expr: " + exp.toString());
				}
			}

			targetMethodReturnTypeName = targetMethodReturnTypeName.replaceAll("<[A-Za-z0-9_$? ]+>", "<?>");

			// Remove comments from expression before string conversion to prevent line
			// comments from breaking Java syntax
			Expression cleanExpr = targetCall.getExpression().clone();
			cleanExpr.removeComment();

			String assignStmt = targetMethodReturnTypeName + " _methodResult__ = " + cleanExpr + ";";
			try {
				Statement targetCallWithAssignment = StaticJavaParser.parseStatement(assignStmt);
				targetCall.getComment().ifPresent(targetCallWithAssignment::setComment);

				// Replace directly on the AST node
				if (targetCall.replace(targetCallWithAssignment)) {
					targetCallToConsider = targetCallWithAssignment;
				} else {
					log.error("Failed to replace target call with assignment in AST.");
				}
			} catch (Exception e) {
				log.error("Parse problem while adapting test case with statement: \n" + "\n postcond is: " + postCond
						+ "\n oracle is: " + oracle + "\n target call is: " + targetCall
						+ "\n adapted assignment statement is: " + assignStmt);
			}
		}

		try {
			Statement assertStmt = StaticJavaParser.parseStatement("org.junit.Assert.assertTrue(" + oracle + ");");
			assertStmt.setLineComment(comment);

			// Fetch the fresh parent block statements list to ensure the node is found
			BlockStmt parentBlock = (BlockStmt) targetCallToConsider.getParentNode()
					.orElseThrow(() -> new IllegalStateException("Target statement has no parent block."));
			parentBlock.getStatements().addAfter(assertStmt, targetCallToConsider);
		} catch (Exception e) {
			throw e;
		}
	}

	private static void addAssumeClause(Specification spec, Statement targetStmt, ExpressionStmt targetCall,
			NodeList<Statement> insertionPoint, String targetMethodName) {
		String guard = spec.getGuard().getConditionText();
		String condToAssume = null;
		String comment = null;
		if (guard != null && !guard.isEmpty()) {
			condToAssume = replaceFormalParamsWithActualValues(guard, targetCall);
			comment = "** "
					+ (spec instanceof PreSpecification ? "Precondition on which " : "Guard on which the oracle of ")
					+ "method " + targetMethodName + " depends: " + guard;
		} else if (!(spec instanceof PreSpecification)) {
			if (!spec.getGuard().getDescription().isEmpty()) {
				/*
				 * This test case was searched even if the guard was not explicitly modelled.
				 * Thus, we must manually validate that the guard actually holds. We set the
				 * assumeTrue(false) to be manually adapted, and assertTrue(false) to enforce
				 * the noticing this checkpoint
				 */
				Statement checkpointStmt1 = StaticJavaParser
						.parseStatement("boolean ___WANT_TO_HIGHLIGHT_UNMODELED_CONDITIONS__ = false;");
				checkpointStmt1
						.setLineComment("Checkpoint as memento of manually checking that the proper assumptions hold.");
				insertionPoint.addBefore(checkpointStmt1, targetStmt);
				Statement checkpointStmt2 = StaticJavaParser.parseStatement(
						"if (___WANT_TO_HIGHLIGHT_UNMODELED_CONDITIONS__) throw new RuntimeException();");
				insertionPoint.addBefore(checkpointStmt2, targetStmt);
				condToAssume = "\"PLEASE_ADD_RIGHT_CONDITION_HERE\".equals(\"PLEASE_ADD_RIGHT_CONDITION_HERE\")";
				comment = "** Toradocu failed to model the guard of this oracle, adapt this assumption manually: "
						+ spec.getGuard().getDescription();
			} else {
				condToAssume = "true";
				comment = "** According to Toradocu, this oracle has no guard (no condition/description were identified)";
			}
		}
		if (condToAssume != null) {
			try {
				Statement assumeStmt = StaticJavaParser
						.parseStatement("org.junit.Assume.assumeTrue(" + condToAssume + ");");
				assumeStmt.setLineComment(comment);
				insertionPoint.addBefore(assumeStmt, targetStmt);
			} catch (Throwable e) {
				throw e;
			}
		}
	}

	private static String replaceFormalParamsWithActualValues(String guardString, ExpressionStmt callStmt) {
		String ret = guardString;

		// replace receiverObject with receiver from target
		Expression callExpr = callStmt.getExpression();
		if (callExpr.isVariableDeclarationExpr()) {
			callExpr = callExpr.asVariableDeclarationExpr().getVariable(0).getInitializer().get();
		} else if (callExpr.isAssignExpr()) {
			callExpr = callExpr.asAssignExpr().getValue();
		}
		if (!callExpr.isMethodCallExpr() && !callExpr.isObjectCreationExpr()) {
			// Manage case in which the return type is explicitly casted
			if (callExpr.isCastExpr()) {
				callExpr = callExpr.asCastExpr().getExpression();
			}
			if (!callExpr.isMethodCallExpr() && !callExpr.isObjectCreationExpr()) {
				throw new RuntimeException("This type of target call is not handled yet: " + callExpr);
			}
		}
		if (callExpr.isMethodCallExpr() && callExpr.asMethodCallExpr().getScope().isPresent()) {
			ret = ret.replace("receiverObjectID", callExpr.asMethodCallExpr().getScope().get().toString());
		}
		if (callExpr.isObjectCreationExpr() && ret.contains("receiverObjectID")) {
			ret = ret.replace("receiverObjectID", callExpr.asObjectCreationExpr().getTypeAsString());
		}

		// replace methodResult with result from target
		if (callStmt.getExpression().isVariableDeclarationExpr()) {
			ret = ret.replace("methodResultID",
					callStmt.getExpression().asVariableDeclarationExpr().getVariable(0).getName().toString());
		} else if (callStmt.getExpression().isAssignExpr()) {
			ret = ret.replace("methodResultID",
					callStmt.getExpression().asAssignExpr().getTarget().asNameExpr().getName().toString());
		} else if (ret.contains("methodResultID")) {
			ret = ret.replace("methodResultID", "_methodResult__");
		}

		// replace args[i] with arguments from target
		int index = 0;
		NodeList<Expression> args = callExpr.isMethodCallExpr() ? callExpr.asMethodCallExpr().getArguments()
				: callExpr.asObjectCreationExpr().getArguments();
		for (Expression arg : args) {
			if (arg.isCastExpr()) {
				ret = ret.replace("args[" + index + "]", "(" + arg.toString() + ")");
			} else {
				ret = ret.replace("args[" + index + "]", /* "((" + type + ") */ arg.toString());
			}
			++index;
		}
		return ret;
	}
}
