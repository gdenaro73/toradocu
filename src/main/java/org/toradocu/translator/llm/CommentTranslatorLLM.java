package org.toradocu.translator.llm;

import static java.util.stream.Collectors.toList;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collections;
import java.util.HashMap;
import java.util.HashSet;
import java.util.IdentityHashMap;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.regex.Matcher;
import java.util.regex.Pattern;

import org.slf4j.Logger;
import org.slf4j.LoggerFactory;
import org.toradocu.conf.Configuration;
import org.toradocu.extractor.DocumentedExecutable;
import org.toradocu.extractor.DocumentedParameter;
import org.toradocu.translator.llm.MethodsSpecification.MethodDetails;

import randoop.condition.specification.Guard;
import randoop.condition.specification.Identifiers;
import randoop.condition.specification.Operation;
import randoop.condition.specification.OperationSpecification;
import randoop.condition.specification.PostSpecification;
import randoop.condition.specification.PreSpecification;
import randoop.condition.specification.Property;
import randoop.condition.specification.Specification;
import randoop.condition.specification.ThrowsSpecification;

public class CommentTranslatorLLM {

	private static final Logger log = LoggerFactory.getLogger(CommentTranslatorLLM.class);

	/**
	 * Nested map scoping tags by DocumentedExecutable member. The inner
	 * IdentityHashMap preserves reference equality (==) for Specification instances
	 * within the context of that specific method member.
	 */
	private static final Map<DocumentedExecutable, Map<Specification, String>> specTagMap = new HashMap<>();

	private static final Set<String> PRIMITIVES = new HashSet<>(
			Arrays.asList("byte", "short", "int", "long", "float", "double", "boolean", "char"));

	private static boolean isPrimitive(String type) {
		return PRIMITIVES.contains(type);
	}

	/**
	 * Returns the deterministic identifier tag associated with the specification in
	 * the context of a given method member.
	 *
	 * @param member the method member
	 * @param spec   the specification instance
	 * @return the deterministic tag string (e.g., "18_P_1"), or null if unmapped
	 */
	public static String getSpecTag(DocumentedExecutable member, Specification spec) {
		Map<Specification, String> memberTags = specTagMap.get(member);
		return memberTags != null ? memberTags.get(spec) : null;
	}

	public static Map<DocumentedExecutable, OperationSpecification> createSpecifications(
			List<DocumentedExecutable> members, List<MethodDetails> methodsSpecs) {
		Map<DocumentedExecutable, OperationSpecification> specs = new LinkedHashMap<>();
		Set<MethodDetails> matchedMethodSpecs = new HashSet<>();
		specTagMap.clear();

		for (DocumentedExecutable member : members) {
			StringBuilder paramsSignature = new StringBuilder();
			for (DocumentedParameter param : member.getParameters()) {
				String paramString = param.getType().getSimpleName() + " " + param.getName();
				paramsSignature.append(paramString).append(", ");
			}
			if (paramsSignature.length() != 0) {
				paramsSignature.setLength(paramsSignature.length() - 2);
			}
			String methodSignature = member.getName() + "(" + paramsSignature.toString() + ")";

			// Pass 1: Try strict exact parameter matching first
			List<Integer> targetIndices = findMatchingIndices(methodsSpecs, methodSignature, false);

			// Pass 2: Fall back to generic single-letter matching ONLY if no exact match
			// was found
			if (targetIndices.isEmpty()) {
				targetIndices = findMatchingIndices(methodsSpecs, methodSignature, true);
				if (targetIndices.size() > 1) {
					targetIndices = Collections
							.singletonList(selectBestMatch(methodsSpecs, targetIndices, methodSignature));
				}
			}

			for (int mIdx : targetIndices) {
				MethodDetails methodDetails = methodsSpecs.get(mIdx);
				int methodOrder = mIdx + 1; // 1-based order in JSON

				matchedMethodSpecs.add(methodDetails);
				Operation operation = Operation.getOperation(member.getExecutable());
				List<String> paramNames = member.getParameters().stream().map(DocumentedParameter::getName)
						.collect(toList());
				Map<String, String> argsMap = createArgsMap(paramNames);
				Identifiers identifiers = new Identifiers(paramNames, Configuration.RECEIVER,
						Configuration.RETURN_VALUE);
				OperationSpecification spec = new OperationSpecification(operation, identifiers);

				boolean foundSpecification = false;

				List<PreSpecification> preSpecifications = new ArrayList<>();
				for (org.toradocu.translator.llm.MethodsSpecification.PreSpecification preSpecification : methodDetails
						.getPreSpecifications()) {
					if (preSpecification.isSuccessfullyTranslated()) {
						String conditionText = replaceWithArgs(preSpecification.getConditionText(), argsMap);
						conditionText = conditionText.replace("receiverObject", "receiverObjectID");
						final Guard guard = new Guard(preSpecification.getDescription(), conditionText);
						PreSpecification presSpec = new PreSpecification(preSpecification.getDescription(), guard);
						preSpecifications.add(presSpec);
						foundSpecification = true;
					}
				}
				spec.addParamSpecifications(preSpecifications);

				List<ThrowsSpecification> throwsSpecifications = new ArrayList<>();
				List<org.toradocu.translator.llm.MethodsSpecification.ThrowSpecification> throwList = methodDetails
						.getThrowSpecifications();
				for (int j = 0; j < throwList.size(); j++) {
					org.toradocu.translator.llm.MethodsSpecification.ThrowSpecification throwSpecification = throwList
							.get(j);
					int throwIndex = j + 1; // 1-based index in group
					if (throwSpecification.isSuccessfullyTranslated()) {
						String conditionText = replaceWithArgs(throwSpecification.getConditionText(), argsMap);
						if (conditionText.equals("undefined")) {
							conditionText = "true";
						}
						conditionText = conditionText.replace("receiverObject", "receiverObjectID");
						final Guard guard = new Guard(throwSpecification.getDescription(), conditionText);
						ThrowsSpecification throwSpec = new ThrowsSpecification(throwSpecification.getDescription(),
								guard, throwSpecification.getExceptionType());
						throwsSpecifications.add(throwSpec);
						foundSpecification = true;

						specTagMap.computeIfAbsent(member, m -> new IdentityHashMap<>()).put(throwSpec,
								methodOrder + "_T_" + throwIndex);
					}
				}
				spec.addThrowsSpecifications(throwsSpecifications);

				List<PostSpecification> postSpecifications = new ArrayList<>();
				List<org.toradocu.translator.llm.MethodsSpecification.PostSpecification> postList = methodDetails
						.getPostSpecifications();
				for (int k = 0; k < postList.size(); k++) {
					org.toradocu.translator.llm.MethodsSpecification.PostSpecification postSpecification = postList
							.get(k);
					int postIndex = k + 1; // 1-based index in group
					if (postSpecification.isSuccessfullyTranslated()) {
						String conditionText = replaceWithArgs(postSpecification.getConditionText(), argsMap);
						conditionText = conditionText.replace("receiverObject", "receiverObjectID");
						if (conditionText.equals("undefined")) {
							conditionText = "true";
						}
						final Guard guard = new Guard(postSpecification.getDescription(), conditionText);
						String expectedResult = replaceWithArgs(postSpecification.getExpectedResult(), argsMap);
						expectedResult = expectedResult.replace("methodResult", "methodResultID");
						expectedResult = expectedResult.replace("receiverObject", "receiverObjectID");
						Property prop = new Property(postSpecification.getDescription(), expectedResult);
						PostSpecification postSpec = new PostSpecification(postSpecification.getDescription(), guard,
								prop);
						postSpecifications.add(postSpec);
						foundSpecification = true;

						specTagMap.computeIfAbsent(member, m -> new IdentityHashMap<>()).put(postSpec,
								methodOrder + "_P_" + postIndex);
					}
				}
				spec.addReturnSpecifications(postSpecifications);

				if (foundSpecification) {
					if (specs.containsKey(member)) {
						log.error("Overwriting existing specification for executable member: {}", methodSignature);
					}
					specs.put(member, spec);
				}
			}
		}

		for (MethodDetails methodDetails : methodsSpecs) {
			if (!matchedMethodSpecs.contains(methodDetails)) {
				log.error("JSON specification failed to match with any class specification: {}",
						methodDetails.getSignature());
			}
		}

		return specs;
	}

	private static int selectBestMatch(List<MethodDetails> methodsSpecs, List<Integer> indices, String memberSig) {
		int bestIdx = indices.get(0);
		int maxScore = -1;

		List<String> memberParamTypes = extractParamTypes(normalizeSignature(memberSig));
		List<String> memberParamNames = extractParamNames(memberSig);

		for (int idx : indices) {
			String jsonSig = methodsSpecs.get(idx).getSignature();
			List<String> jsonParamTypes = extractParamTypes(normalizeSignature(jsonSig));
			List<String> jsonParamNames = extractParamNames(jsonSig);

			int score = 0;
			for (int i = 0; i < Math.min(jsonParamTypes.size(), memberParamTypes.size()); i++) {
				if (jsonParamTypes.get(i).equals(memberParamTypes.get(i))) {
					score += 2; // Exact type match weight
				}
				if (i < jsonParamNames.size() && i < memberParamNames.size()
						&& jsonParamNames.get(i).equals(memberParamNames.get(i))) {
					score += 1; // Parameter name match weight
				}
			}
			if (score > maxScore) {
				maxScore = score;
				bestIdx = idx;
			}
		}
		return bestIdx;
	}

	private static List<String> extractParamNames(String sig) {
		List<String> names = new ArrayList<>();
		int openParen = sig.indexOf('(');
		int closeParen = sig.lastIndexOf(')');
		if (openParen == -1 || closeParen == -1 || openParen >= closeParen) {
			return names;
		}
		String paramsStr = sig.substring(openParen + 1, closeParen).trim();
		if (paramsStr.isEmpty()) {
			return names;
		}
		for (String param : paramsStr.split(",")) {
			String[] tokens = param.trim().split("\\s+");
			if (tokens.length > 1) {
				names.add(tokens[tokens.length - 1]);
			}
		}
		return names;
	}

	private static List<Integer> findMatchingIndices(List<MethodDetails> methodsSpecs, String methodSignature,
			boolean allowGenericFallback) {
		List<Integer> indices = new ArrayList<>();
		for (int mIdx = 0; mIdx < methodsSpecs.size(); mIdx++) {
			MethodDetails methodDetails = methodsSpecs.get(mIdx);
			if (signaturesMatch(methodDetails.getSignature(), methodSignature, allowGenericFallback)) {
				indices.add(mIdx);
			}
		}
		return indices;
	}

	/**
	 * Matches two method signatures by comparing normalized simple method names and
	 * parameter type lists while ignoring FQNs, generics, and parameter names.
	 */
	private static boolean signaturesMatch(String jsonSig, String memberSig, boolean allowGenericFallback) {
		if (jsonSig == null || memberSig == null) {
			return false;
		}
		if (jsonSig.equals(memberSig)) {
			return true;
		}

		String normJson = normalizeSignature(jsonSig);
		String normMember = normalizeSignature(memberSig);

		if (normJson.equals(normMember)) {
			return true;
		}

		String jsonMethodName = extractMethodName(normJson);
		String memberMethodName = extractMethodName(normMember);

		if (!jsonMethodName.equals(memberMethodName)) {
			return false;
		}

		List<String> jsonParamTypes = extractParamTypes(normJson);
		List<String> memberParamTypes = extractParamTypes(normMember);

		if (jsonParamTypes.size() != memberParamTypes.size()) {
			return false;
		}

		for (int i = 0; i < jsonParamTypes.size(); i++) {
			String jsonType = jsonParamTypes.get(i);
			String memberType = memberParamTypes.get(i);

			if (jsonType.equals(memberType)) {
				continue;
			}

			// Generic fallback is only evaluated when explicitly enabled
			// Generic fallback is only evaluated when explicitly enabled
			if (allowGenericFallback) {
				int jsonArrayDim = 0;
				String jsonBase = jsonType;
				while (jsonBase.endsWith("[]")) {
					jsonArrayDim++;
					jsonBase = jsonBase.substring(0, jsonBase.length() - 2);
				}

				int memberArrayDim = 0;
				String memberBase = memberType;
				while (memberBase.endsWith("[]")) {
					memberArrayDim++;
					memberBase = memberBase.substring(0, memberBase.length() - 2);
				}

				// Accept single-letter (e.g., T, E) or multi-character generic names (e.g.,
				// FUNC)
				// ONLY if the target member parameter is NOT a primitive type
				boolean isGenericIdentifier = jsonBase.matches("[A-Z0-9_]+");
				boolean isMemberPrimitive = isPrimitive(memberBase);

				if (isGenericIdentifier && jsonArrayDim == memberArrayDim && !isMemberPrimitive) {
					continue;
				}
			}

			return false;
		}

		return true;
	}

	private static String normalizeSignature(String signature) {
		if (signature == null) {
			return "";
		}
		String result = signature;

		// Step 1: Remove generic type parameters <...> (including nested generics)
		while (result.contains("<") && result.contains(">")) {
			result = result.replaceAll("<[^<>]*>", "");
		}

		// Step 2: Normalize varargs to array syntax
		result = result.replaceAll("\\.\\.\\.", "[]");

		// Step 3: Remove package prefixes (e.g.
		// org.apache.commons.collections4.Predicate -> Predicate)
		result = result.replaceAll("\\b[a-zA-Z_][a-zA-Z0-9_]*\\.", "");

		// Step 4: Normalize spaces
		return result.replaceAll("\\s+", " ").trim();
	}

	private static String extractMethodName(String sig) {
		int parenIdx = sig.indexOf('(');
		String namePart = (parenIdx != -1) ? sig.substring(0, parenIdx).trim() : sig.trim();

		// Extract the last token before '(' to skip return type/modifiers if present
		String[] tokens = namePart.split("\\s+");
		if (tokens.length > 0) {
			namePart = tokens[tokens.length - 1];
		}

		// Strip any remaining package/enclosing class prefix
		int lastDot = namePart.lastIndexOf('.');
		if (lastDot != -1) {
			namePart = namePart.substring(lastDot + 1);
		}
		return namePart;
	}

	private static List<String> extractParamTypes(String sig) {
		List<String> types = new ArrayList<>();
		int openParen = sig.indexOf('(');
		int closeParen = sig.lastIndexOf(')');

		if (openParen == -1 || closeParen == -1 || openParen >= closeParen) {
			return types;
		}

		String paramsStr = sig.substring(openParen + 1, closeParen).trim();
		if (paramsStr.isEmpty()) {
			return types;
		}

		// Split parameters while ignoring commas inside generic type brackets <...>
		int depth = 0;
		StringBuilder currentParam = new StringBuilder();
		List<String> params = new ArrayList<>();
		for (char c : paramsStr.toCharArray()) {
			if (c == '<')
				depth++;
			else if (c == '>')
				depth--;

			if (c == ',' && depth == 0) {
				params.add(currentParam.toString().trim());
				currentParam.setLength(0);
			} else {
				currentParam.append(c);
			}
		}
		if (currentParam.length() > 0) {
			params.add(currentParam.toString().trim());
		}

		for (String param : params) {
			if (!param.isEmpty()) {
				String[] tokens = param.split("\\s+");
				List<String> cleanTokens = new ArrayList<>();
				for (String token : tokens) {
					if (!token.startsWith("@") && !token.equals("final")) {
						cleanTokens.add(token);
					}
				}
				if (!cleanTokens.isEmpty()) {
					String typeStr = cleanTokens.get(0);
					// Strip package prefix if present
					int lastDot = typeStr.lastIndexOf('.');
					if (lastDot != -1) {
						typeStr = typeStr.substring(lastDot + 1);
					}
					types.add(typeStr);
				}
			}
		}
		return types;
	}

	private static Map<String, String> createArgsMap(List<String> paramNames) {
		Map<String, String> map = new HashMap<>();
		int i = 0;
		for (String parName : paramNames) {
			map.put(parName, "args[" + i + "]");
			i = i + 1;
		}
		return map;
	}

	private static String replaceWithArgs(String input, Map<String, String> argsMap) {
		List<String> tokens = tokenize(input);

		List<String> processed = new ArrayList<>();
		for (int i = 0; i < tokens.size(); i++) {
			String t = tokens.get(i);
			String prev = (i > 0) ? tokens.get(i - 1) : null;

			// Replace only standalone identifiers, not member names after '.'
			if (isVariable(t) && argsMap.containsKey(t) && !".".equals(prev)) {
				processed.add(argsMap.get(t));
			} else {
				processed.add(t);
			}
		}

		String recomposed = recompose(processed);
		return recomposed;
	}

	// Regex for tokens (using non-capturing groups internally to preserve main
	// group indexing)
	private static final Pattern TOKEN_PATTERN = Pattern
			.compile("\\s*(?:(0[xX][0-9a-fA-F]+[lL]?|(?:\\d+(?:\\.\\d*)?|\\.\\d+)(?:[eE][+-]?\\d+)?[fFdDlL]?)|" + // Group
																													// 1:
																													// numbers
																													// (including
																													// scientific
																													// notation
																													// &
																													// hex)
					"([a-zA-Z_][a-zA-Z0-9_]*)|" + // Group 2: identifiers
					"(==|!=|>=|<=|&&|\\|\\||->|<<|>>|[()!<>])|" + // Group 3: operators and parentheses
					"(\"(?:[^\"\\\\]|\\\\.)*\")|" + // Group 4: string literals
					"('(?:[^'\\\\]|\\\\.)*')|" + // Group 5: character literals
					"(.))" // Group 6: fallback single char
			);

	private static List<String> tokenize(String input) {
		List<String> tokens = new ArrayList<>();
		Matcher m = TOKEN_PATTERN.matcher(input);

		while (m.find()) {
			if (m.group(1) != null)
				tokens.add(m.group(1)); // number
			else if (m.group(2) != null)
				tokens.add(m.group(2)); // identifier
			else if (m.group(3) != null)
				tokens.add(m.group(3)); // operator
			else if (m.group(4) != null)
				tokens.add(m.group(4)); // string literal
			else if (m.group(5) != null)
				tokens.add(m.group(5)); // character literal
			else if (m.group(6) != null)
				tokens.add(m.group(6)); // fallback
		}
		return tokens;
	}

	// Detect if a token is a variable (identifier)
	private static boolean isVariable(String token) {
		return token.matches("[a-zA-Z_][a-zA-Z0-9_]*");
	}

	// Recompose tokens into a string
	private static String recompose(List<String> tokens) {
		StringBuilder sb = new StringBuilder();
		for (int i = 0; i < tokens.size(); i++) {
			String t = tokens.get(i);

			// Add space between identifiers, numbers, and literals
			if (i > 0 && needsSpace(tokens.get(i - 1), t)) {
				sb.append(" ");
			}
			sb.append(t);
		}
		return sb.toString();
	}

	private static boolean needsSpace(String prev, String curr) {
		return prev.matches(".*[a-zA-Z0-9_\\]\"]$") && curr.matches("^[a-zA-Z0-9_].*");
	}

}
