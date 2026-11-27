package org.toradocu.generator;

import static org.toradocu.Toradocu.configuration;

import com.github.javaparser.ParseProblemException;
import com.github.javaparser.StaticJavaParser;
import com.github.javaparser.ast.CompilationUnit;
import com.github.javaparser.ast.NodeList;
import com.github.javaparser.ast.PackageDeclaration;
import com.github.javaparser.ast.body.BodyDeclaration;
import com.github.javaparser.ast.body.ClassOrInterfaceDeclaration;
import com.github.javaparser.ast.body.ConstructorDeclaration;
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
import com.github.javaparser.utils.Log;

import edu.stanford.nlp.semgraph.SemanticGraph;

import java.io.BufferedOutputStream;
import java.io.File;
import java.io.FileNotFoundException;
import java.io.FileOutputStream;
import java.io.FileWriter;
import java.io.IOException;
import java.io.InputStream;
import java.io.OutputStream;
import java.lang.reflect.Type;
import java.net.URL;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.Paths;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.Map.Entry;
import java.util.Optional;

import javax.tools.JavaCompiler;
import javax.tools.ToolProvider;

import org.apache.commons.io.FileUtils;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;
import org.toradocu.extractor.Comment;
import org.toradocu.extractor.DocumentedExecutable;
import org.toradocu.extractor.DocumentedParameter;
import org.toradocu.translator.Parser;
import org.toradocu.translator.PropositionSeries;
import org.toradocu.translator.Matcher;
import org.toradocu.translator.Matcher.WordType;
import org.toradocu.util.Checks;
import randoop.condition.specification.OperationSpecification;
import randoop.condition.specification.PostSpecification;
import randoop.condition.specification.PreSpecification;
import randoop.condition.specification.Specification;
import randoop.condition.specification.ThrowsSpecification;

/**
 * The test case generator. The method {@code createTests} of this class creates
 * the test cases for a list of {@code ExecutableMember}.
 */
public class TestGenerator {
	public static final int MAX_EVALUATORS_PER_EVOSUITE_CALL = 10;
	public static final String EVALUATORS_FOLDER = "";
	public static final String TESTCASES_FOLDER = "";
	private static final String EVALUATOR_TEMPLATE_NAME = "EvoSuiteEvaluator_Template";
	private static final JavaCompiler compiler = ToolProvider.getSystemJavaCompiler();

	/** {@code Logger} for this class. */
	private static final Logger log = LoggerFactory.getLogger(TestGenerator.class);

	/*
	 * We generate a test case for a given contract (i.e., test case is related to a
	 * "focal" contract). In turn the contract relates to a method, which thus is
	 * the focal method of the test case.
	 */
	private static class TestCaseInfo {
		String testName;
		Specification focalContract;
		DocumentedExecutable focalMethod;

		TestCaseInfo(String testName, DocumentedExecutable focalMethod, Specification focalContract) {
			this.testName = testName;
			this.focalMethod = focalMethod;
			this.focalContract = focalContract;
		}
	}

	/* An evaluator relates to a target method: targetClassName.targetMethodName */
	private static class EvaluatorInfo {
		String evaluatorClassName;
		String targetClassName;
		String targetMethodName;

		EvaluatorInfo(String evaluatorClassName, String targetClassName, DocumentedExecutable method) {
			this.evaluatorClassName = evaluatorClassName;
			this.targetClassName = targetClassName;
			this.targetMethodName = bytecodeStyleSignature(method);
		}

		String asEvosuiteParameter() {
			return targetClassName + "," + targetMethodName + "," + evaluatorClassName;
		}
	}

	/*
	 * An evaluator group includes a set of evaluators that shall be passed to
	 * evosuite in a single run, and the information on the test cases that we
	 * expect to find in the file system as a result. After evosuite terminates, we
	 * can check the presence of the corresponding test cases by name, and can
	 * associate them with corresponding oracles based on the TestCaseInfo data.
	 */
	private static class EvaluatorGroup {
		ArrayList<EvaluatorInfo> evaluators = new ArrayList<>();
		ArrayList<TestCaseInfo> expectedTestCases = new ArrayList<>();
		int numOfFocalContracts = 0;

		String asEvosuiteParameter() {
			if (evaluators.isEmpty()) {
				return "";
			}
			String s = evaluators.get(0).asEvosuiteParameter();
			for (int i = 1; i < evaluators.size(); ++i) {
				s += ":" + evaluators.get(i).asEvosuiteParameter();
			}
			return s;
		}

		void addItem(String evaluatorName, String correspondingTestName, DocumentedExecutable method,
				Specification spec, boolean countAsNewFocalContract) {
			evaluators.add(new EvaluatorInfo(evaluatorName, method.getDeclaringClass().getCanonicalName(), method));
			expectedTestCases.add(new TestCaseInfo(correspondingTestName, method, spec));
			if (countAsNewFocalContract) {
				++numOfFocalContracts;
			}
		}
	}

	/**
	 * Creates evaluators to allow EvoSuite to check fitness wrt the given
	 * {@code specs}, and then launches EvoSuite with the evaluators as fitness
	 * functions to generate the test cases. This method creates two evaluators for
	 * each property {@code spec} learned with Toradocu for each method:
	 * 
	 * - an evaluator aimed at generating a test case that shows an execution for
	 * which the {@code spec} holds - an evaluator aimed at generating a test case
	 * that shows an execution for which the {@code spec} is violated (if any)
	 * 
	 * Recall that, in the case of Postconditions, The evaluator will enforce that
	 * the test cases reach method-exits with no exception.
	 *
	 * Usually we expect that the first evaluator can be satisfied, while the second
	 * could be unsatisfiable if there are no bugs. However, there is also the risk
	 * that we end up with discovering the weakness of some property {@code spec}
	 * derived with Toradocu.
	 *
	 * NB: we generate test cases for Throws-specs and Postcondition-specs with
	 * non-empty guards. This method raises an error if the following assumption is
	 * vilated: The specs with empty guards can include either a single Throws spec
	 * with empty guard, or a set of Postcondition-spec (but no Throws-spec).
	 * 
	 * @param specifications the specifications (to be tested) learned with Toadocu.
	 *                       Must not be null.
	 */
	public static void createTests(Map<DocumentedExecutable, OperationSpecification> specifications)
			throws IOException {
		// Check for abstract class and skip generation if abstract
		String claxPathStr = configuration.getTargetClass().replace(".", "/");
		String claxToSearch = "";
		String innerClaxToSearch = "";
		if (claxPathStr.contains("$")) {
			claxToSearch = claxPathStr.substring(claxPathStr.lastIndexOf("/") + 1, claxPathStr.lastIndexOf("$"));
			innerClaxToSearch = claxPathStr.substring(claxPathStr.lastIndexOf("$") + 1);
			claxPathStr = claxPathStr.substring(0, claxPathStr.lastIndexOf("$"));
		} else {
			claxToSearch = claxPathStr.substring(claxPathStr.lastIndexOf("/") + 1);
		}
		String testedClaxDir = configuration.sourceDir.toString() + "/" + claxPathStr + ".java";
		File testedClax = new File(testedClaxDir);
		CompilationUnit cu = null;
		try {
			cu = StaticJavaParser.parse(testedClax);
		} catch (FileNotFoundException e) {
			e.printStackTrace();
		}
		Optional<ClassOrInterfaceDeclaration> oClax = cu.getClassByName(claxToSearch);
		if (oClax.isPresent()) {
			ClassOrInterfaceDeclaration clax = oClax.get();
			if (innerClaxToSearch.isEmpty()) {
				if (clax.isAbstract()) {
					log.warn("Abstract class found! Oracle generation skipped.");
					return;
				}
			} else {
				// Manage inner classes
				NodeList<BodyDeclaration<?>> members = clax.getMembers();
				boolean found = false;
				for (BodyDeclaration<?> member : members) {
					if (member.isClassOrInterfaceDeclaration()) {
						ClassOrInterfaceDeclaration innerClax = member.asClassOrInterfaceDeclaration();
						if (innerClax.getName().asString().equals(innerClaxToSearch))
							if (!innerClax.isAbstract())
								found = true;
						break;
					}
				}
				if (!found) {
					log.warn("Abstract inner class found! Oracle generation skipped.");
					return;
				}
			}
		} else {
			log.error("Class not found in class file! Are you sure it's not an interface?");
			return;
		}

		Checks.nonNullParameter(specifications, "specifications");

		if (specifications.isEmpty()) {
			log.error("Test generation skipedd, as the set of specs is empty");
			return;
		}

		// Create output directory where evaluators are saved.
		final Path evaluatorsDir = Paths.get(configuration.getEvaluatorsOutputDir()).resolve(EVALUATORS_FOLDER);
		final boolean evaluatorsDirCreationSucceeded = createOutputDir(evaluatorsDir.toString(), false);
		if (!evaluatorsDirCreationSucceeded) {
			log.error("Test generation failed, cannot create dir:" + evaluatorsDir);
			return;
		}

		// Create output directory where test cases are saved.
		final Path testsDir = Paths.get(configuration.getTestOutputDir()).resolve(TESTCASES_FOLDER);
		final boolean testsDirCreationSucceeded = createOutputDir(testsDir.toString(), false);
		if (!testsDirCreationSucceeded) {
			log.error("Test generation failed, cannot create dir:" + testsDir);
			return;
		}

		// Step 1/3: Create evaluators
		String classpathTarget = ".";
		for (URL cp : configuration.classDirs) {
			classpathTarget += ":" + cp.getPath();
		}
		int evaluatorNumber = 0;
		List<EvaluatorGroup> evaluatorGroups = new ArrayList<>();

		for (DocumentedExecutable method : specifications.keySet()) {
			String packageName = method.getDeclaringClass().getPackage().getName();
			if (!createOutputDir(evaluatorsDir + File.separator + packageName.replace('.', File.separator.charAt(0)),
					false)) {
				throw new RuntimeException(
						"Problems with creating package dir: " + packageName.replace('.', File.separator.charAt(0)));
			}

			OperationSpecification specification = specifications.get(method);
			ArrayList<Specification> targetSpecs = new ArrayList<>();
			targetSpecs.addAll(specification.getThrowsSpecifications());
			targetSpecs.addAll(specification.getPostSpecifications());
			for (Specification spec : targetSpecs) {
				ArrayList<String> guards = new ArrayList<>();
				ArrayList<String> excludingGuards = new ArrayList<>();

				// The perspective test shall satisfy the precondition of the focal spec
				boolean specGuardEmpty = false;
				boolean unmodeledGuard = false;
				try {
					guards.add(getGuardAsString(spec, method, targetSpecs));
				} catch (EmptyGuardException e) {
					specGuardEmpty = true;
				} catch (UnmodeledGuardException e) {
					unmodeledGuard = true;
				}

				// The perspective test shall satisfy all preconditions of the method
				for (PreSpecification precond : specification.getPreSpecifications()) {
					String precondGuard = precond.getGuard().getConditionText();
					if (precondGuard != null && !precondGuard.isEmpty()) {
						guards.add(precondGuard);
					}
				}

				// Only for test cases that aim to failure detection (i.e. guards -> not(post
				// cond)),
				// the perspective test shall not hit any throws-spec (but the current one, if
				// the current one is a throws-spec)
				for (ThrowsSpecification thowsSpec : specification.getThrowsSpecifications()) {
					if (thowsSpec == spec) {
						continue;
					}
					String throwsGuard = thowsSpec.getGuard().getConditionText();
					if (throwsGuard != null && !throwsGuard.isEmpty()) {
						excludingGuards.add(throwsGuard);
						/*
						 * String precondStr = "!(" + throwsGuard + ")"; // negate the guard of the
						 * throws spec guards.add(precondStr);
						 */
					}
				}

				// The perspective test aims to the target postconditions
				String postCond = getPostCondAsString(spec, method);

				if (postCond.isEmpty() && (specGuardEmpty || unmodeledGuard)) {
					log.error("* Method " + configuration.getTargetClass() + "." + method.getSignature()
							+ ": Skipping spec with both empty/unmodeled guard and empty/unmodeled post condition: "
							+ spec);
					TestGeneratorSummaryData._I().incTestGenerationErrors();
					continue;
				}
				boolean unmodeled = unmodeledGuard || postCond.isEmpty();

				// We then generate the 2 evaluators that refer to the guards and the postconds
				if (evaluatorGroups.isEmpty() || evaluatorNumber % MAX_EVALUATORS_PER_EVOSUITE_CALL == 0) {
					evaluatorGroups.add(new EvaluatorGroup());
					// starts a new group of <evaluatorDefs, test case assertions>
				}
				EvaluatorGroup evaluators = evaluatorGroups.get(evaluatorGroups.size() - 1);

				// Retrieve deterministic tag based on JSON structure (e.g. "2_P_1")
				String specTag = org.toradocu.translator.llm.CommentTranslatorLLM.getSpecTag(method, spec);
				if (specTag == null) {
					specTag = String.valueOf(evaluatorNumber + 1); // Fallback if unmapped
				}

				// ...an evaluator to search for a test case that satisfies the given
				// postcondition
				final String evaluatorBaseName = "EvoSuiteEvaluator_" + specTag;
				final String evaluatorBaseQualifiedName = (packageName.isEmpty() ? "" : packageName + ".")
						+ evaluatorBaseName;
				String evaluatorName = evaluatorBaseName + (unmodeled ? "_unmodeled" : "");
				String evaluatorQualifiedName = evaluatorBaseQualifiedName + (unmodeled ? "_unmodeled" : "");

				final String testBaseName = configuration.getTargetClass() + "_" + specTag;
				final String testName = testBaseName + (unmodeled ? "_unmodeled" : "") + "_Test";

				// This evaluator aims to a test case that hit the contract, thus we do not use
				// the "excludingGuards" here
				int compilationResult = createEvaluator(method, guards.toArray(new String[0]), new String[0],
						new String[] { postCond }, spec instanceof ThrowsSpecification, false, evaluatorName,
						evaluatorsDir, classpathTarget);
				if (compilationResult != 0) {
					log.error("Compilation error for: " + evaluatorName);
				} else {
					evaluators.addItem(evaluatorQualifiedName, testName, method, spec, true);
					TestGeneratorSummaryData._I().incGeneratedPositiveEvaluators();

					if (!unmodeled) {
						// ...an evaluator to search for a test case that violates the given
						// postcondition
						final String evaluatorForViolationName = evaluatorBaseName + "_failure";
						final String evaluatorForViolationQualifiedName = evaluatorBaseQualifiedName + "_failure";
						final String testForViolationName = testBaseName + "_failure_Test";

						evaluators.addItem(evaluatorForViolationQualifiedName, testForViolationName, method, spec,
								false);
						// This evaluator aims to a test case that hit the contract, thus we DO USE the
						// "excludingGuards" here
						createEvaluator(method, guards.toArray(new String[0]), excludingGuards.toArray(new String[0]),
								new String[] { postCond }, spec instanceof ThrowsSpecification, true,
								evaluatorForViolationName, evaluatorsDir, classpathTarget);
						TestGeneratorSummaryData._I().incGeneratedNegativeEvaluators();
						/*
						 * RATIONALE: if postCond != empty - guardUnmodeled: possibly we may violate the
						 * postcond out of the guard (which we cannot automatically check for) --> it
						 * does not make much sense to generate tests for failures -->(and we must
						 * manually set the assumption later on in the positive test). - guardModeled,
						 * and given: basic case --> yes, we try to generate tests for failures -
						 * guardModeled, but empty: the postcond is unguarded, --> it makes still sense
						 * to generate tests for failures else, if postCond == empty --> it is
						 * impossible to generate tests for failures -->(and we must manually set the
						 * assertion later on in the positive test).
						 */
					}
					evaluatorNumber += 1;
				}
			}
		}

		// Step 2/3: Generate test cases by launching EvoSuite with the evaluators as
		// fitness function
		if (evaluatorNumber > 0) {
			log.info("Going to generate test cases for " + evaluatorNumber + " oracles");
		} else {
			log.info("Did not find any oracles for which test cases shall be generated");
		}
		GuidedGenerationReport reportGeneration = new GuidedGenerationReport();

		HashMap<String, Integer> evosuiteLaunches = new HashMap<String, Integer>();
		for (int i = 0; i < evaluatorGroups.size(); ++i) {

			int evosuiteBudget = evaluatorGroups.get(i).numOfFocalContracts * configuration.getEvoSuiteBudget();
			evosuiteBudget = evosuiteBudget < 60 ? 60 : evosuiteBudget;

			// Count Evosuite budget per single class and store it
			if (evosuiteLaunches.containsKey(configuration.getTargetClass())) {
				int tmpBudget = evosuiteLaunches.get(configuration.getTargetClass());
				evosuiteLaunches.put(configuration.getTargetClass(), tmpBudget + evosuiteBudget);
			} else {
				evosuiteLaunches.put(configuration.getTargetClass(), evosuiteBudget);
			}

			/*
			 * // Count number of Evosuite launchs per single class and store it if
			 * (evosuiteLaunches.containsKey(configuration.getTargetClass())) { int launches
			 * = evosuiteLaunches.get(configuration.getTargetClass());
			 * evosuiteLaunches.put(configuration.getTargetClass(), launches + 1); } else {
			 * evosuiteLaunches.put(configuration.getTargetClass(), 1); }
			 */

			// Launch EvoSuite
			List<String> evosuiteCommand = buildEvoSuiteCommand(evaluatorGroups.get(i).asEvosuiteParameter(),
					evaluatorsDir, testsDir, evosuiteBudget);
			final Path evosuiteLogFilePath = evaluatorsDir.resolve("evosuite-log-" + i + ".txt");
			try {
				log.info("EvoSuite -Dpath_condition parameter: " + evaluatorGroups.get(i).asEvosuiteParameter());
				Process processEvosuite = launchProcess(evosuiteCommand, evosuiteLogFilePath);
				log.info("Launched EvoSuite process, command line: " + evosuiteCommand.stream().reduce("", (s1, s2) -> {
					return s1 + " " + s2;
				}));
				try {
					processEvosuite.waitFor();
				} catch (InterruptedException e) {
					// the performer was shut down: kill the EvoSuite job
					log.info("Unexpected InterruptedException while running EvoSuite: " + e);
					processEvosuite.destroy();
				}
			} catch (IOException e) {
				log.error("Unexpected I/O error while running EvoSuite: " + e);
				throw new RuntimeException(e);
			}

			// Step 3/3: Enrich the generated test cases with assumptions and assertions
			ArrayList<TestCaseInfo> assertionsToAddInTestCases = evaluatorGroups.get(i).expectedTestCases;
			for (TestCaseInfo testCaseInfo : assertionsToAddInTestCases) {
				try {
					TestCaseInstrumentor.enrichTestWithOracle(testsDir, testCaseInfo.testName, testCaseInfo.focalMethod,
							testCaseInfo.focalContract, specifications);
					reportGeneration.buildReport(testsDir, testCaseInfo.testName, configuration.getTargetClass(),
							testCaseInfo.focalMethod.getSignature(), testCaseInfo.focalContract);
				} catch (ParseProblemException e) {
					log.error(
							"Error during parsing. This probably means that a generated test case contains some compilation errors.",
							e);
				}
			}
		}
		// Store number of Evosuite launches in csv file
		evosuiteBudgetsToCSV(evosuiteLaunches);
		// Generate report
		reportGeneration.generateReport();
	}

	private static String getPostCondAsString(Specification spec, DocumentedExecutable method) {
		String postCond;
		if (spec instanceof PostSpecification) {
			postCond = ((PostSpecification) spec).getProperty().getConditionText();
			if (postCond == null || postCond.isEmpty()) {
				if (((PostSpecification) spec).getProperty().getDescription().isEmpty()) {
					log.error("* Method " + configuration.getTargetClass() + "." + method.getSignature()
							+ ": Post conditions has empty property for spec: " + spec);
					TestGeneratorSummaryData._I().incEmptyPostConditions();
				} else {
					log.info("* Method " + configuration.getTargetClass() + "." + method.getSignature()
							+ ": Unmodeled postcondition for spec: " + spec);
					TestGeneratorSummaryData._I().incUnmodeledPostConditions();
					// TODO: how do we deal with specs for which there exist a postcondition, but
					// Toradocu failed to map the corresponding condition?
				}
				postCond = "";
			}
		} else if (spec instanceof ThrowsSpecification) {
			postCond = ((ThrowsSpecification) spec).getExceptionTypeName();
			if (postCond == null || postCond.isEmpty()) {
				if (((ThrowsSpecification) spec).getDescription().isEmpty()) {
					log.error("* Method " + configuration.getTargetClass() + "." + method.getSignature()
							+ ": Throws spec has empty property for spec: " + spec);
					TestGeneratorSummaryData._I().incEmptyPostConditions();
				} else {
					log.info("* Method " + configuration.getTargetClass() + "." + method.getSignature()
							+ ": Unmodeled exeception for spec: " + spec);
					TestGeneratorSummaryData._I().incUnmodeledPostConditions();
					// TODO: how do we deal with specs for which there exist a postcondition, but
					// Toradocu failed to map the corresponding condition?
				}
				postCond = "";
			}
		} else {
			log.error("* Method " + configuration.getTargetClass() + "." + method.getSignature()
					+ ": This type of target spec is not handled yet: " + spec);
			TestGeneratorSummaryData._I().incTestGenerationErrors();
			throw new RuntimeException("Should never happen");
		}
		return postCond;
	}

	private static class EmptyGuardException extends Exception {
	}

	private static class UnmodeledGuardException extends Exception {
	}

	private static String getGuardAsString(Specification spec, DocumentedExecutable method,
			ArrayList<Specification> targetSpecs) throws EmptyGuardException, UnmodeledGuardException {
		String grd = spec.getGuard().getConditionText();
		if (grd != null && !grd.isEmpty()) {
			log.debug("* Method " + configuration.getTargetClass() + "." + method.getSignature()
					+ ": Guarded spec found: " + spec);
			// The perspective test shall satisfy the guard of the target spec
			return grd;
		} else if (spec.getGuard().getDescription().isEmpty()) {
			// In this case there is no guard indeed
			log.debug("* Method " + configuration.getTargetClass() + "." + method.getSignature()
					+ ": Unguarded spec found: " + spec);
			if (spec instanceof ThrowsSpecification) {
				if (targetSpecs.size() > 1)
					log.error("Method " + configuration.getTargetClass() + "." + method.getSignature() + ": We have "
							+ targetSpecs.size()
							+ " specs. However, it does not make sense to have more than a spec when there is an unguarded thorws-spec.");
				log.error("** SPECS ARE: " + targetSpecs);
				TestGeneratorSummaryData._I().incTestGenerationErrors();
			}
			throw new EmptyGuardException();
		} else {
			log.info("* Method " + configuration.getTargetClass() + "." + method.getSignature()
					+ ": Unmodeled guard found for spec: " + spec);
			TestGeneratorSummaryData._I().incUnmodeledGuards();
			// TODO: how do we deal with specs for which there exist a guard, but Toradocu
			// failed to map the guard to a condition?
			// At the moment, we try to generate a test case that satisfies the path
			// condition, but it is not clear if this makes sense.
			throw new UnmodeledGuardException();
		}
	}

	private static void evosuiteBudgetsToCSV(HashMap<String, Integer> evosuiteBudgets) throws IOException {
		File evoBudgetsFile = new File("EvosuiteBudgets.csv");
		if (!evoBudgetsFile.exists()) {
			evoBudgetsFile.createNewFile();
			try {
				FileWriter myWriter = new FileWriter(evoBudgetsFile);
				myWriter.write("class" + ";" + "budget" + System.lineSeparator());
				myWriter.close();
			} catch (IOException e) {
				log.error(
						"An error occurred during the creation of the csv file containing the Evosuite budget per class.",
						e);
			}
		}
		for (Entry<String, Integer> claxBudget : evosuiteBudgets.entrySet()) {
			String clax = claxBudget.getKey();
			int budget = claxBudget.getValue();
			try {
				FileWriter myWriter = new FileWriter(evoBudgetsFile, true);
				myWriter.write("\"" + clax + "\"" + ";" + budget + System.lineSeparator());
				myWriter.close();
			} catch (IOException e) {
				log.error(
						"An error occurred during the filling of the csv file containing the Evosuite budget per class.",
						e);
			}
		}
	}

	/**
	 * Creates and launches an external process.
	 * 
	 * @param commandLine a {@link List}{@code <}{@link String}{@code >}, the
	 *                    command line to launch the process in the format expected
	 *                    by {@link ProcessBuilder}.
	 * @param logFilePath a {@link Path} to a log file where stdout and stderr of
	 *                    the process will be redirected.
	 * @return the created {@link Process}.
	 * @throws IOException if thrown by {@link ProcessBuilder#start()}.
	 */
	private static Process launchProcess(List<String> commandLine, Path logFilePath) throws IOException {
		final ProcessBuilder pb = new ProcessBuilder(commandLine).redirectErrorStream(true)
				.redirectOutput(logFilePath.toFile());
		final Process pr = pb.start();
		return pr;
	}

	/**
	 * Builds the command line for invoking EvoSuite.
	 * 
	 * @param evaluatorDefsForEvoSuite
	 * @param outputDir
	 * @param testsDir
	 * 
	 * @return a command line in the format of a
	 *         {@link List}{@code <}{@link String}{@code >}, suitable to be passed
	 *         to a {@link ProcessBuilder}.
	 */
	private static List<String> buildEvoSuiteCommand(String evaluatorDefsForEvoSuite, Path outputDir, Path testsDir,
			int evosuiteBudget) {
		final String targetClass = configuration.getTargetClass();
		final List<String> retVal = new ArrayList<String>();
		String classpathTarget = outputDir.toString();
		for (URL cp : configuration.classDirs) {
			classpathTarget += ":" + cp.getPath();
		}
		retVal.add(configuration.getJava8path());
		// retVal.add("-Xmx16G"); //4G
		retVal.add("-jar");
		retVal.add(configuration.getEvoSuiteJar());
		retVal.add("-class");
		retVal.add(targetClass);
		retVal.add("-mem");
		retVal.add("4096"); // 16384
		retVal.add("-DCP=" + classpathTarget);
		retVal.add("-Dassertions=false");
		// retVal.add("-Dglobal_timeout=" + configuration.getEvoSuiteBudget());
		// retVal.add("-Dsearch_budget=" + configuration.getEvoSuiteBudget());
		retVal.add("-Dsearch_budget=" + evosuiteBudget);
		retVal.add("-Dreport_dir=" + outputDir);
		retVal.add("-Dtest_dir=" + testsDir);
		retVal.add("-Dvirtual_fs=true"); // -Dvirtual_fs=false
		// retVal.add("-Dselection_function=ROULETTEWHEEL"); // non-standard
		retVal.add("-Dcriterion=PATHCONDITION");
		// retVal.add("-Dcriterion=PATHCONDITION:BRANCH:EXCEPTION:METHOD:METHODNOEXCEPTION:CBRANCH");
		retVal.add("-Demit_tests_for_criterion=PATHCONDITION");
		retVal.add("-Dpath_condition_target=LAST_ONLY");
		retVal.add("-Dpost_condition_check=true");
		retVal.add("-Dsushi_statistics=true");
		retVal.add("-Dinline=true");
		// retVal.add("-Dsushi_modifiers_local_search=true"); // non-standard
		retVal.add("-Duse_minimizer_during_crossover=false");
		// retVal.add("-Davoid_replicas_of_individuals=true"); // non-standard
		// retVal.add("-Dno_change_iterations_before_reset=30"); // non-standard
		// retVal.add("-Dno_runtime_dependency");
		retVal.add("-Dpath_condition_evaluators_dir=" + outputDir);
		retVal.add("-Demit_tests_incrementally=true");
		// retVal.add("-Dreset_static_fields=true");
		// retVal.add("-Dcrossover_function=SUSHI_HYBRID"); // non-standard
		retVal.add("-Dalgorithm=DYNAMOSA");
		retVal.add("-generateMOSuite");
		retVal.add("-Dpath_condition=" + evaluatorDefsForEvoSuite);
		retVal.add("-Dcheck_path_conditions_only_for_direct_calls=true");

		return retVal;
	}

	/**
	 * Creates the directory specified by {@code outputDir}.
	 *
	 * @param outputDir the directory to be created
	 * @return {@code true} if the creation succeeded, {@code false} otherwise
	 */
	private static boolean createOutputDir(String outputDir, boolean clear) {
		boolean creationSucceeded = true;
		final File outDir = new File(outputDir);
		if (outDir.exists()) {
			if (clear) {
				try {
					FileUtils.deleteDirectory(outDir);
				} catch (IOException e) {
					log.error("Error while deleting previous content of folder: " + outputDir);
				}
			}
		}
		if (!outDir.exists()) {
			creationSucceeded = outDir.mkdirs();
		}
		if (!creationSucceeded) {
			log.error("Error during creation of directory: " + outputDir);
		}
		return creationSucceeded;
	}

	/**
	 * Creates a new evaluator for the given {@code method}.
	 *
	 * @param method                   method for which an evaluator will be
	 *                                 created, must not be null
	 * @param guardString              the condition that the evaluator must
	 *                                 address, must not be null
	 * @param evaluatorName            name of the file where the newly created
	 *                                 evaluator is saved, must not be null
	 * @param outputDir
	 * @param classpathForCompilation
	 * @param lookForPostCondViolation
	 */
	private static int createEvaluator(DocumentedExecutable method, String guards[], String excludingGuards[],
			String postConds[], boolean isThrows, boolean lookForPostCondViolation, String evaluatorName,
			Path outputDir, String classpathForCompilation) {
		Checks.nonNullParameter(method, "method");
		Checks.nonNullParameter(guards, "guardStrings");
		Checks.nonNullParameter(evaluatorName, "evaluatorName");

		final InputStream evaluatorTemplate = ClassLoader
				.getSystemResourceAsStream(EVALUATOR_TEMPLATE_NAME + ".template");
		CompilationUnit cu = StaticJavaParser.parse(evaluatorTemplate);

		// Set the correct package for the newly created evaluator
		String packageName = method.getDeclaringClass().getPackage().getName();
		cu.setPackageDeclaration(new PackageDeclaration(StaticJavaParser.parseName(packageName)));
		cu.findFirst(ClassOrInterfaceDeclaration.class, c -> c.getNameAsString().equals(EVALUATOR_TEMPLATE_NAME))
				.ifPresent(c -> c.setName(evaluatorName));

		// Set the correct name for the newly created evaluator
		cu.findFirst(ConstructorDeclaration.class, c -> c.getNameAsString().equals(EVALUATOR_TEMPLATE_NAME))
				.ifPresent(c -> c.setName(evaluatorName));

		// Customize and emit the evaluator
		new EvaluatorModifierVisitor().visit(cu, new EvaluatorModifierVisitor.InstrumentationData(method, guards,
				excludingGuards, postConds, isThrows, lookForPostCondViolation));
		final Path evaluatorFolder = outputDir.resolve(packageName.replace('.', '/'));
		final Path evaluatorPath = evaluatorFolder.resolve(evaluatorName + ".java");
		try (FileOutputStream output = new FileOutputStream(new File(evaluatorPath.toString()))) {
			output.write(cu.toString().getBytes());
		} catch (IOException e) {
			log.error("Error while writing the evaluator to file: " + evaluatorPath, e);
		}

		// compile the evaluator
		final Path javacLogFilePath = evaluatorFolder.resolve("javac-log-" + evaluatorName + ".txt");
		final String[] javacParameters = { "-cp", classpathForCompilation, "-d", outputDir.toString(),
				evaluatorPath.toString() };
		int compilationResult;
		try (final OutputStream w = new BufferedOutputStream(Files.newOutputStream(javacLogFilePath))) {
			compilationResult = compiler.run(null, w, w, javacParameters);
		} catch (IOException e) {
			log.error("[Test generator] Unexpected I/O error while creating evaluator compilation log file "
					+ javacLogFilePath.toString() + ": " + e);
			throw new RuntimeException(e);
		}
		return compilationResult;
	}

	private static String bytecodeStyleSignature(DocumentedExecutable method) {
		boolean isConstructor = method.isConstructor();

		// Extract simple method name (e.g., "predicatedBag" instead of
		// "org.apache.commons.collections4.BagUtils.predicatedBag")
		String methodName;
		if (isConstructor) {
			methodName = "<init>";
		} else {
			String fullName = method.getName();
			int lastDot = fullName.lastIndexOf('.');
			methodName = (lastDot != -1) ? fullName.substring(lastDot + 1) : fullName;
		}

		StringBuilder formatted = new StringBuilder(methodName).append("(");

		// Format parameter types using reflection
		java.lang.reflect.Executable executable = method.getExecutable();
		for (Class<?> paramType : executable.getParameterTypes()) {
			formatted.append(bytecodeStyleType(paramType.getName()));
		}
		formatted.append(")");

		// Append return type descriptor
		if (isConstructor) {
			formatted.append("V");
		} else if (executable instanceof java.lang.reflect.Method) {
			Class<?> returnType = ((java.lang.reflect.Method) executable).getReturnType();
			formatted.append(bytecodeStyleType(returnType.getName()));
		} else {
			formatted.append("V");
		}

		return formatted.toString();
	}

	private static String bytecodeStyleType(String typeName) {
		if (typeName.equals("int") || typeName.equals("I")) {
			return "I";
		} else if (typeName.equals("byte") || typeName.equals("B")) {
			return "B";
		} else if (typeName.equals("short") || typeName.equals("S")) {
			return "S";
		} else if (typeName.equals("long") || typeName.equals("J")) {
			return "J";
		} else if (typeName.equals("char") || typeName.equals("C")) {
			return "C";
		} else if (typeName.equals("boolean") || typeName.equals("Z")) {
			return "Z";
		} else if (typeName.equals("double") || typeName.equals("D")) {
			return "D";
		} else if (typeName.equals("float") || typeName.equals("F")) {
			return "F";
		} else if (typeName.equals("void") || typeName.equals("V")) {
			return "V";
		} else if (typeName.charAt(0) == '[' || typeName.endsWith("[]")) {
			String arrayItemType = typeName.charAt(0) == '[' ? typeName.substring(1)
					: typeName.substring(0, typeName.length() - 2);
			return "[" + bytecodeStyleType(arrayItemType);
		} else {
			typeName = pruneTypeErasure(typeName);
			typeName = typeName.replace('.', '/');
			if (typeName.charAt(0) != 'L') {
				typeName = "L" + typeName + ";";
			}
			return typeName;
		}
	}

	private static String pruneTypeErasure(String typeOrStringThatContainsTypes) {
		String stringWithRawTypes = typeOrStringThatContainsTypes;
		ArrayList<Integer> beingAt_stack = new ArrayList<>();
		for (int i = 0; i < stringWithRawTypes.length(); ++i) {
			char c = stringWithRawTypes.charAt(i);
			if (c == '<') {
				beingAt_stack.add(i);
			} else if (c == '>') {
				if (beingAt_stack.isEmpty()) {
					throw new RuntimeException("Shuld never happen: Wrong generic-type nesting");
				}
				int beginAt = beingAt_stack.remove(beingAt_stack.size() - 1);
				int endAt = i;
				if (beingAt_stack.isEmpty()) {
					stringWithRawTypes = stringWithRawTypes.substring(0, beginAt)
							+ stringWithRawTypes.substring(endAt + 1);
					i = beginAt - 1;
				} // else: skip nested type erasure
			}
		}
		return stringWithRawTypes;
	}

}
