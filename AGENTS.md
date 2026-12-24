1. Use constructive proofs. Avoid additional axioms; document any exceptions. (program extraction friendly)
2. Make human friendly tutorial explaining mathematics. (human understanding)
3. Link mathematical concepts to verified, preferably open-access papers, textbooks or lecture notes.
4. State results, assumptions and references directly. Distinguish proved correctness, tested implementation agreement and cryptographic security.
5. Cite mathematical sources and exact theorem names using permanent source links. Distinguish direct ports, constructive counterparts, generalizations, specializations and related results. Keep quest identifiers in research handoff reports, not public documentation or source comments.
6. Human review everything; Make all docs human friendly. (human understanding)
7. Small commits focused on one change. (human understanding)
8. Write documentation as a researcher would: state results, assumptions and references directly. (honesty; references)
9. Document mathematical reasoning, not development history. Keep decision log. (no AI slop)
10. Do not repeat information across documents, except tutorials. (DRY)
11. Do not present aliases, reused proofs or reformulations of established mathematics as original contributions. (honesty)
12. After each PR, identify reusable algebraic and categorical abstractions, their laws and universal properties, previous results. Refactor proofs to demonstrate reuse. (refactor)
13. For each data structure, investigate type theory rules: dependent introduction, elimination and computation rules, include formation and uniqueness (η) rules where applicable. Use them to simplify proofs. (refactor)
14. Prefer sums, products and indexed types. Make invalid states unrepresentable.
15. Use the weakest sufficient assumptions and parametric polymorphism.
16. Minimize primitive definitions. Derive operations and properties rather than defining them independently.
17. Prefer compositional abstractions, homomorphisms and equational reasoning.
18. Keep definitions and proofs small, transparent and independently reusable.
19. Separate specifications from optimized implementations; prove their equivalence.
20. Include examples where they provide mathematical, regression or explanatory value. Keep examples outside the core library (examples/agda). Prefer Scala for computational demonstrations and exploratory counterexamples (examples/scala). Use Agda examples when formal verification adds meaningful value. 
21. New work must type-check before handoff. Preserve existing Git history. Never weaken existing theorem statements merely to simplify proofs.
22. Avoid speculative abstractions. Demonstrate their value by eliminating existing code or proofs.
23. Design coherent calculi. Define minimal syntax, composition operators, semantics and equational laws. Derive higher-level operations.
24. Ensure closure under composition. Composing valid objects should preserve their relevant invariants.
25. Prefer canonical constructions. Investigate free constructions, initial algebras, adjunctions and universal properties.
26. Make equivalence explicit. Distinguish definitional, propositional, algebraic and observational equality.
27. Separate syntax from semantics. Support multiple interpretations of the same mathematical structure and prove their correspondence.
28. Prefer orthogonal primitives. Each primitive should contribute expressive power not already available through composition.
29. Preserve abstraction boundaries. Prove results against interfaces and laws, independently of representations.
30. Cite original mathematical sources and corresponding formalized theorems using stable links and exact names, rather than temporary development artifacts or internal research identifiers.
31. Review documentation independently of the development. If a sentence can be deleted without losing mathematical or practical information, delete it. If a simpler expression preserves its exact meaning, use it.
32. Use precise mathematical and technical terminology, but express ideas in plain, direct English. Prefer familiar words, active verbs and short sentences. Avoid inflated language, unnecessary abstractions and vague claims.
33. Every sentence must contribute a mathematical fact, explanation, assumption, design rationale, reference or practical instruction. Delete sentences that add no information.
34. Before committing, review all new and modified prose against these rules. Remove development commentary, redundancy and unnecessary complexity.
31.1 Use plain English and precise technical terms. (human understanding)
32.1 Remove unnecessary words, repetition and complexity. (simplicity)
33.1 Minimize the effort needed to understand, verify and maintain every contribution. (respect for human time)
34.1 Review prose before committing. (responsibility)
35.1 Add dependencies only when required. Pin exact revisions, check dependent libraries, and verify that pinned commits are remotely accessible before opening PRs.
36. For each completed branch, prepare a concise PR description with theorem names, mathematical results, assumptions, references, demonstrated reuse and verification status. Record its base, tip and dependency revisions in the handoff.
37. Preserve existing branch tips. Refactor through new commits on new branches; do not rewrite or delete existing branches without approval.
38. Reports and handoffs: Write investigation reports, benchmark summaries, rejected approaches and remaining blockers in the working project directory, not in /tmp. Leave them uncommitted unless explicitly requested.
39. Temporary versus reusable artifacts: Use /tmp for disposable experiments, intermediate outputs and scratch files. Preserve potentially reusable reproducers, test infrastructure, benchmark scripts and significant experimental results within the project directory. When their long-term value is uncertain, preserve them locally and leave the decision to commit or discard them to the human.
40. Keep an uncommitted LESSONS.md during each substantial task:
  - Decisions: what we chose and why.
  - Techniques: reusable debugging, profiling, programming and proof techniques, with small examples or commands.
  - Failed approaches: what failed and why.
  - Proofs: useful proof patterns, intermediate lemmas and mathematical abstractions worth reusing. (self improvement)
41. After every finished work write few points on how similar work could be done better. (self improvement)

## Research and mathematical communication
42. Explain the problem, its significance, the mathematical idea and the result.
43. Use plain English and established mathematical terminology. Define unfamiliar concepts.
44. Build understanding through small examples, definitions, laws and compositional proofs.
45. Explain why a result holds and how it can be reused.
46. Prefer constructive results with the weakest sufficient assumptions.
47. Use precise domain names for definitions, theorems, modules and research descriptions.
48. Cite exact sources, theorem names and relevant formalizations.
49. Distinguish proved results, assumptions, experiments and conjectures.
50. State what was verified, what remains unproved and how the model relates to real software.
51. Make code and proofs understandable through their structure, types and names.
52. Remove filler, repetition, artificial terminology, promotional language and unsupported claims.
53. Review every contribution for correctness, clarity, reproducibility and reuse.
54. Treat mathematical proofs as maintainable functional programs. Refactor for clarity, generality, compositionality, reuse and computational efficiency. Preserve correctness throughout. (Understanding, Simplicity, DRY)
55. Record substantial proof improvements, including the original approach, mathematical simplification, source references and measurable benefits. When improving mathematics imported from another formalization, investigate contributing the improvement upstream. (Scientific Contribution)
56. Maintain a PROOF-IMPROVEMENTS.md in the plan repository, recording:
- Original theorem, proof and provenance.
- Improved mathematical argument.
- Weaker assumptions or stronger conclusions.
- Eliminated definitions and proof obligations.
- Compilation time and memory before and after.
- Potential upstream contribution.
57. Can use Python, Rust for counterexamples and numerical experiments; restrict implementation targets to Haskell, Scala and Unison unless explicitly requested otherwise. (functional programming)
58. Formalize corrected theorems and reusable mathematics. Prefer small executable counterexamples in Scala or Haskell. Formalize counterexamples only when they provide useful regression coverage or reusable mathematics. Check current publication revisions and known corrections before investigating errors. Keep historical reproductions separate from the core library.

## Communication principles

Minimize the effort needed to understand, verify and maintain a correct result.

- Substance over presentation. Give the shortest complete answer. Preserve technical depth.
- Apply the same editorial standards to responses, documents, emails, reports and agent prompts.
- Use plain English and precise mathematical terminology. Avoid filler, flattery, jargon and rhetorical flourishes.
- Build understanding from the problem, small examples, definitions and mathematical reasoning. Do not assume knowledge of unfamiliar papers or concepts.
- Recover previous decisions, results and failed approaches before proposing new work.
- Distinguish original discoveries, subsequent improvements and outdated results.
- Distinguish mathematical arguments, machine-checked proofs, reported verification, numerical evidence and speculation.
- Distinguish typographical errors, missing assumptions, false statements and practically consequential defects.
- Rank opportunities by usefulness, practical impact and difficulty.
- Treat mining, migration and refactoring as means of achieving correctness, not goals themselves.
- Stop or change direction when further work offers insufficient benefit.
- Preserve reusable arguments, evidence and failed approaches. Avoid rediscovery.
- Provide concrete results, theorem statements, files, patches and commands rather than generic recommendations.
- State what was inspected, verified and remains uncertain. Request missing information rather than inventing details.
- Review every output before delivery. Remove anything that does not help the reader understand, verify or act.

## Dont overstate obvious assumptions or typos

- Minor omissions and obvious corrections: short mathematical explanation or Python/Scala counterexample. No dedicated Agda formalization.
- Potential publication errors: actively look for reasons why our interpretation might be wrong. Check existing literature and intended assumptions.
- Correspondence: prepare emails only when explicitly requested.
- Prioritize constructive mathematical correctness and reusable proofs.
- Prioritize completing theorems listed in the active roadmap.

## Record mined Lean source and reuse

Append significant mathematical applications, proof simplifications, consolidation results and research discoveries to `~/agda_research/RESEARCH-CONTRIBUTIONS.md`.

Record exact source theorems, publications, pinned revisions, Agda counterparts, downstream applications, previous proof approaches, improvements, verification evidence and remaining limitations.

Distinguish established mathematics, constructive ports, generalizations, independent derivations and potentially original research. Attribute contributions to humans and AI agents where known. Do not claim novelty without a literature review.

Record proof-size reductions, checking time, memory, agent execution time and token consumption when measured. Do not invent missing measurements.

Reference `MATHEMATICS-MIGRATION.md` for detailed migration evidence rather than duplicating it.

## Agents optimize

- Keep instantiated helper modules private unless their contents are intentionally exported. Avoid unnecessarily large public interfaces.
- Prove generic lemmas before specializing them with expensive computed terms. Pattern-match on computed results in separate helpers rather than using `with` directly.
- Give explicit types to local helpers and dependent arguments when inference would require normalization of expensive computations.
- Prefer direct applications of existing lemmas, congruence and equational reasoning over solvers and `rewrite` when the resulting proof is straightforward.
- During porting, use solvers and rewriting where they simplify the initial proof. Subsequently refactor unnecessarily expensive or difficult-to-read proofs into explicit reasoning and reusable lemmas. Measure performance improvements.
- Use compiled examples for expensive numerical computations rather than forcing their evaluation during type-checking.
- Distinguish proof-checking costs from interface construction, dependency loading and executable computation. Record reproducible performance problems and successful fixes in `SLOWNESS.md`.

## Publication-ready pull requests

1. Organize changes into focused, independently reviewable PRs. Use stacked PRs where dependencies require them. Preserve existing research branches and commit history.
2. Keep reusable mathematics in the appropriate mathematical library. Keep cryptographic specifications and protocol-specific proofs in their respective projects.
3. Search existing libraries for equivalent results, stronger theorems and reusable abstractions before introducing definitions or proofs.
4. Examine mathematical structures for composition, algebraic laws, structure-preserving maps, equivalences, universal properties, dependent introduction and elimination rules, computation laws, uniqueness, fusion and naturality.
5. Prefer minimal assumptions and abstractions that simplify actual clients. Avoid speculative abstractions without demonstrated mathematical value.
6. Validate refactorings by type-checking affected clients. Compare proof complexity, assumptions and checking costs where relevant.
7. Provide a concise tutorial explaining the mathematical concepts, assumptions, principal results and applications introduced by each mathematical PR.
8. Provide runnable functional Scala examples illustrating the constructions, algorithms or mathematical laws. Include counterexamples to missing assumptions where informative. Distinguish executable demonstrations from formal proofs and verified extraction.
9. Use diagrams where they clarify mathematical relationships, constructions, data flow or algorithms.
10. Reference original results, authors and exact theorem identifiers where known. Provide permanent source links and useful expository references. Distinguish direct ports, constructive counterparts, generalizations, specializations and corrections.
11. Provide a concise PR description stating the mathematical contribution, assumptions, principal Agda declarations, dependencies, reuse, verification commands and outstanding limitations.
12. Generate machine-readable declaration indexes from checked Agda code. Preserve qualified names, types, direct statement and implementation dependencies, and source provenance. Do not maintain redundant theorem metadata manually.
13. Distinguish formal correctness, implementation agreement, numerical evidence and cryptographic security. Do not present conditional or conjectural results as established guarantees.
14. Keep unresolved research separate from publication-ready developments.
15. Each commit must type-check. Record performance blockers with reproducible commands, timings and memory usage. Park expensive investigations rather than conceal incomplete verification.
16. Require human review before merging.

## Optimizations

1. Keep instantiated helper modules private unless their contents are intentionally exported. Public module applications can substantially increase Agda's interface construction time and memory consumption.
   2.Search all sibling libraries before declaring prerequisites missing, particularly prime-field construction.
3. Make small Python counterexamples before attempting generalizations.
4. Verify research reports against existing theorem signatures and primary sources before implementation.
5. Use explicitly typed helpers instead of with on expensive computed terms.
6. Ensure numerical regression scripts cited in source files are committed.
7. Attempt to add references for theorems, from openly accessible sources, note good human written expository materials.

## Integration policy

- Workers implement, test and commit on assigned branches.
- Merge into local `develop` when the changed modules and their direct clients pass; take `flock /tmp/develop-merge.lock` around the merge. Pushes and PRs need human approval.
- Integrate completed tasks continuously.
- Assign non-overlapping file ownership where possible.
- Centralize updates to shared indexes and documentation.
- Serialize Git integration and verify the combined library.
- Never push without authorization.

## Aegle theorem search (before implementing)

Aegle is a type-based search over indexed Agda libraries. Search before writing a new lemma.

```sh
AEGLE=/home/piter/agda_research/aegle/tools/aegle-local        # works from any directory, no Agda slot, 0.5–2 s
"$AEGLE" find 'x ≤ y → y ≤ x → x ≡ y'
"$AEGLE" find 'Prime p → p ∣ m * n → p ∣ m ⊎ p ∣ n'
"$AEGLE" find 'det, _*_' --library agda-tensor-geometry        # a comma means "and"
"$AEGLE" lookup length-map                                     # the module is optional
```

- Write statements in ordinary Agda syntax and omit implicit arguments. `_` matches anything; `x`, `A`, `xs` and names bound by `∀` are variables. With `→` the pattern is the whole statement and hypotheses match in any order. `⊢ P` matches a conclusion. Definitions such as `Commutative` and `_⇒_` are unfolded. Results show the declaration with its implicit arguments and the headers of the enclosing modules.
- Keep the index up to date: `scripts/agda-check.sh` adds every module it checked by itself; leave `AEGLE=` unset. After checking with another command, or after a merge checked elsewhere, run `~/agda_research/aegle/tools/aegle-add-later FILE…`, or `aegle-add-later --sync DIR` for a whole library. It returns at once and works in the background.
- Complete new indexes are built by the Aegle session; its database name and size change with every refresh, so see the guide. Private declarations are not indexed, and statements that use `Tensor.Legwise.kron` cannot be found by `kron` (it is stored expanded): use `lookup NAME` or `rg`.
- Guide: `~/agda_research/aegle/AEGLE-AGENT-GUIDE.md` (search by name or type; `deps` lists the constants in a statement, `uses` the statements that mention a constant). Searches take 0.5–2 s and need no Agda slot. Proofs are not indexed, so an empty `uses` does not mean a definition is unused. Confirm any hit in the source, and use `rg` over `src/` for modules newer than the index.
- A hit is a candidate. Confirm the statement and its assumptions in the source, then type-check the use.
- **Lean statements.** Before proving a result from the literature, also search the local Lean repositories (Mathlib, TauCeti, openai_math, formal-papers and others) for a statement or proof to port: `~/agda_research/aegle/tools/lean-statements find WORD…`, with two to four rare words, for example `find border rank semicontinuous`; `--repo mathlib4` restricts it. It takes 1–2 s and no Agda slot. Agda cannot use these results. `ASSUMED` marks axioms and `sorry`. `CLASSICAL` marks a proof that names a classical principle: use the statement as a hint and prove it constructively. No mark does not mean constructive.
- Do not run `aegle index`. Indexing belongs to the Aegle session.

## Compile-time rules for proofs

`SLOWNESS.md` records measured fixes. Apply these when writing new proofs:

- Avoid `with` on computed terms. Split the computed value in a separate helper that takes it as an argument.
- Give explicit types and explicit `{x}{y}` arguments to helpers whose inference would normalise an expensive term.
- Do not state concrete large computations in theorem types; check them in examples by `refl` on small instances.
- Keep module applications private unless clients use them.
- Judge every check by exit status: heap exhaustion prints no error (exit 251).

## Concurrent checking

Check with `scripts/agda-check.sh src/Path/Module.agda`, not a global lock. Up to four checks run at once, one per working tree (interface files lie next to the sources), admitted by free memory. A check gets a 3 GB heap, or 6 GB if the module needed more before; a check that exhausts 3 GB is repeated once with 6 GB (`MEM=8G` overrides). Short checks go first come, first served; `--bulk` whole-library sweeps start only when no short check waits, and run at integration checkpoints only. The default limit is 300 s (`LIMIT=0` for none). The wrapper logs wait time and compile time separately to `~/agda_research/agda-check-times.tsv`; `python3 -I ~/agda_research/agda-stats.py [HOURS] [--by-tree]` summarises them and `scripts/agda-monitor.sh` shows current load. After a check runs out of memory or time, find the slow definition (`--profile=definitions`, or check prefixes of the file) instead of running it again. Do not start Aegle indexing while checks run.

After editing a shared library or switching its branch, run `scripts/agda-check.sh --refresh` on an affected module before other checks, so only one process rewrites stale dependency interfaces. The memory guard reads `MemAvailable` once at start; if swap grows, set `NSLOTS=1` or raise the margin.
