package org.toradocu.generator.testcase;

import java.util.List;

import org.toradocu.extractor.Comment;
import org.toradocu.extractor.DocumentedExecutable;
import org.toradocu.translator.Matcher;
import org.toradocu.translator.Matcher.WordType;
import org.toradocu.translator.Parser;
import org.toradocu.translator.PropositionSeries;

import com.github.javaparser.ast.CompilationUnit;
import com.github.javaparser.ast.body.MethodDeclaration;

import edu.stanford.nlp.semgraph.SemanticGraph;
import randoop.condition.specification.PostSpecification;
import randoop.condition.specification.Specification;
import randoop.condition.specification.ThrowsSpecification;

/**
 * Renames generated test methods based on the target executable and the
 * specification being exercised.
 */
public final class TestCaseRenamer {

	private TestCaseRenamer() {
		// Utility class
	}

	/**
	 * Renames all test methods in the given compilation unit according to the
	 * target method and specification.
	 *
	 * @param cu           the compilation unit containing the test methods to rename
	 * @param targetMethod the documented executable under test
	 * @param spec         the specification exercised by the test case
	 */
	public static void renameTestMethods(CompilationUnit cu, DocumentedExecutable targetMethod, Specification spec) {
		String testMethodName = buildTestMethodName(targetMethod, spec);
		List<MethodDeclaration> methodDeclarations = cu.findAll(MethodDeclaration.class);
		for (MethodDeclaration m : methodDeclarations) {
			m.setName(testMethodName);
		}
	}

	static String buildTestMethodName(DocumentedExecutable targetMethod, Specification spec) {
		String targetMethodName = targetMethod.getName().substring(targetMethod.getName().lastIndexOf('.') + 1);
		StringBuilder testMethodName = new StringBuilder("test");
		testMethodName.append(capitalizeFirstChar(targetMethodName));
		testMethodName.append("_");

		if (spec instanceof ThrowsSpecification) {
			ThrowsSpecification throwsSpec = (ThrowsSpecification) spec;
			String excName = throwsSpec.getExceptionTypeName();
			testMethodName.append(excName.substring(excName.lastIndexOf('.') + 1));
			String guardText = spec.getGuard().getDescription();
			testMethodName.append("_");
			testMethodName.append(extractTextForTestName(guardText, targetMethod));
		} else if (spec instanceof PostSpecification) {
			PostSpecification postSpec = (PostSpecification) spec;
			String propertyText = postSpec.getProperty().getDescription();
			testMethodName.append(extractTextForTestName(propertyText, targetMethod));
		}

		return testMethodName.toString();
	}

	private static String extractTextForTestName(String description, DocumentedExecutable method) {
		StringBuilder text = new StringBuilder();
		List<PropositionSeries> props = Parser.parse(new Comment(description), method);
		for (PropositionSeries p : props) {
			SemanticGraph sg = p.getSemanticGraph();
			List<String> words = Matcher.relevantWords(sg.vertexListSorted(), WordType.NN, WordType.WP, WordType.JJ,
					WordType.PR, WordType.FW, WordType.SYM, WordType.VB, WordType.CC, WordType.IN, WordType.TO,
					WordType.EX, WordType.RB, WordType.WRB);
			for (String w : words) {
				text.append(capitalizeFirstChar(w));
			}
		}
		return text.toString().replaceAll("[^A-Za-z_$0-9]", "");
	}

	private static String capitalizeFirstChar(String string) {
		if (string == null || string.isEmpty()) {
			return string;
		}
		return string.substring(0, 1).toUpperCase() + string.substring(1);
	}
}