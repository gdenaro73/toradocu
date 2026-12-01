package org.toradocu.generator.testcase;

import static org.toradocu.Toradocu.configuration;

import java.io.File;
import java.io.FileNotFoundException;
import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.Objects;
import java.util.Optional;
import java.util.function.Supplier;

import org.slf4j.Logger;
import org.slf4j.LoggerFactory;

import com.github.javaparser.StaticJavaParser;
import com.github.javaparser.ast.CompilationUnit;
import com.github.javaparser.symbolsolver.JavaSymbolSolver;
import com.github.javaparser.symbolsolver.resolution.typesolvers.CombinedTypeSolver;
import com.github.javaparser.symbolsolver.resolution.typesolvers.JarTypeSolver;
import com.github.javaparser.symbolsolver.resolution.typesolvers.JavaParserTypeSolver;
import com.github.javaparser.symbolsolver.resolution.typesolvers.ReflectionTypeSolver;

/**
 * Handles locating, parsing (with symbol resolution configured), and persisting
 * generated Java test case files.
 */
public class TestCaseSourceIO {

	private static final Logger log = LoggerFactory.getLogger(TestCaseSourceIO.class);

	private final Supplier<JavaSymbolSolver> symbolSolverSupplier;

	/**
	 * Creates a {@code TestCaseSourceIO} configured from the active Toradocu
	 * configuration.
	 */
	public TestCaseSourceIO() {
		this(TestCaseSourceIO::createDefaultSymbolSolver);
	}

	/**
	 * Creates a {@code TestCaseSourceIO} using the provided {@link JavaSymbolSolver}.
	 */
	TestCaseSourceIO(JavaSymbolSolver symbolSolver) {
		Objects.requireNonNull(symbolSolver, "symbolSolver must not be null");
		this.symbolSolverSupplier = () -> symbolSolver;
	}

	/**
	 * Creates a {@code TestCaseSourceIO} using a lazy supplier for
	 * {@link JavaSymbolSolver}.
	 */
	TestCaseSourceIO(Supplier<JavaSymbolSolver> symbolSolverSupplier) {
		this.symbolSolverSupplier = Objects.requireNonNull(symbolSolverSupplier,
				"symbolSolverSupplier must not be null");
	}

	/**
	 * Resolves the source file path for a fully qualified test class name under
	 * {@code testsDir}.
	 */
	public Path resolveTestCasePath(Path testsDir, String testName) {
		return testsDir.resolve(testName.replace('.', File.separatorChar) + ".java");
	}

	/**
	 * Parses the test case at {@code testCasePath} after configuring JavaParser's
	 * symbol resolver.
	 *
	 * @return the parsed {@link CompilationUnit}, or {@link Optional#empty()} if
	 *         the file does not exist or cannot be opened
	 */
	public Optional<CompilationUnit> parse(Path testCasePath) {
		File testCaseFile = testCasePath.toFile();
		if (!testCaseFile.exists()) {
			return Optional.empty();
		}

		StaticJavaParser.getConfiguration().setSymbolResolver(symbolSolverSupplier.get());
		try {
			return Optional.of(StaticJavaParser.parse(testCaseFile));
		} catch (FileNotFoundException e) {
			log.error("Test case not found while trying to parse it: {}", testCasePath, e);
			return Optional.empty();
		}
	}

	/**
	 * Writes the instrumented {@link CompilationUnit} back to {@code testCasePath}
	 * using UTF-8 encoding.
	 */
	public void write(Path testCasePath, CompilationUnit cu) {
		try {
			Files.write(testCasePath, cu.toString().getBytes(StandardCharsets.UTF_8));
		} catch (IOException e) {
			log.error("Error while writing the enriched test case to file: {}", testCasePath, e);
		}
	}

	private static JavaSymbolSolver createDefaultSymbolSolver() {
		CombinedTypeSolver combinedTypeSolver = new CombinedTypeSolver();
		combinedTypeSolver.add(new JavaParserTypeSolver(configuration.sourceDir));
		combinedTypeSolver.add(new ReflectionTypeSolver(false));
		try {
			combinedTypeSolver.add(new JarTypeSolver(configuration.getEvoSuiteJar()));
		} catch (IOException e) {
			log.error("Wrong path to Evosuite lib.", e);
		}
		return new JavaSymbolSolver(combinedTypeSolver);
	}
}