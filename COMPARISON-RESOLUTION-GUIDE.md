# The comparison papers: core results and retained developments

17 November 2026; formalization and prose status updated 29 November.

The current exposition consists of two core papers and three retained
companions. Each has a separate mathematical question and an ordinary
bibliography. The earlier six-paper organization is preserved as history,
with current-reading links at its entry points.

| Paper | Length | Purpose |
| --- | --- | --- |
| [A Decidable Path Ordering for Gödel's T with Bachmann–Howard Descending Height](16-persistent-marking-termination-ordering/paper.pdf) | 29 pages | The persistent-mark structural ordering, reduction orientation and Bachmann–Howard descending height. |
| [Decidable Ground Comparison for Norm-Controlled Ordinal Assignments](17-permitted-control-canonical-comparison/paper.pdf) | 30 pages | Ground weak/strict/equality decisions for explicitly permitted controls; functional-input weak/strict hardness for those controls and the unchanged standard control. |
| [Identities and Comparison for the Standard Ordinal Collapse](18-standard-control-comparison/paper.pdf) | 37 pages | Identities, one-input order, polynomial heads and certified multivariate fragments for the unchanged standard control. |
| [Source Expressivity and Control Sensitivity of Ordinal Assignments](19-source-expressivity-and-control-sensitivity/paper.pdf) | 18 pages | Arithmetic of actual sources, scalar and unit observers, original-budget head construction, and ground hardness under an additive-one control change. |
| [Controlled Ordinal Descents, Restricted Partitions, and Finite Cartier Observers](20-controlled-descents-and-cartier-observers/paper.pdf) | 14 pages | Restricted-partition transfer, complete finite Cartier observers and exact residue-tuple periods for linked standard-control descent inputs. |

## Why this organization?

The structural ordering has no numerical-control or arithmetic-elimination
dependency. The permitted-control comparison theorem has its own complete
source, residue and elimination development. Joining those two unrelated
proofs would make a long paper without shortening either argument.

The remaining identity, one-variable and multivariate-fragment results
share a control, a numerical language and most foundational mechanisms.
They are combined into one standard-control comparison paper, with one
foundation and one source-applications section. They remain useful because
the chosen-control theorem does not identify its assignments with those
of the original control.

The source remainder has a separate organizing question: what arithmetic
can actual typed sources observe or construct? Its Boolean compiler,
absolute and unit observers, head certificates and control-sensitivity
theorem fit together. Keeping them in a focused paper avoids a large
appendix to the main decision proof and avoids repeating its functional-input
hardness reduction.

The modular material is a coherent count-and-coefficient paper. Its
partition transfer feeds one standard-control comparison result, while
the complete observer and residue-period analysis retain an independent
scope. The new permitted-control proof does not need that route to obtain
its residue tables.

## The actual proof dependencies

The structural paper is independent of the other four. The permitted-control
paper proves its numerical and source foundations locally. The standard-control
paper also proves its central numerical foundations locally; its final source
applications cite the repaired canonical-source interface of the permitted-control
paper, and its polynomial count residues cite the modular paper's transfer theorem.
The source-expressivity paper states and cites that same repaired source interface
and closed evaluator, then proves its own constructions. The modular paper is
self-contained beyond its ordinary published background.

The contextual references in the main numerical paper to the retained results
are not premises of its positive theorem. There is no circular proof dependency.
An independently downloaded PDF identifies its companion references by title
and public link, without requiring a private research-note name.

## Where the earlier material went

| Earlier entry | Current home and disposition |
| --- | --- |
| 05 — Foundations and guide | Needed canonical clauses and repaired norm proof are in the main numerical paper. The standard-control paper retains the recursor-free and internal-level-two source classes. Countervaluation bounds, supplied-source complete-count attainment and the concrete policy witness are in the source-expressivity paper. Numerical predecessor/count lemmas are repeated where needed for independent reading. |
| 06 — Earlier termination ordering | The current structural exposition is the persistent-mark paper. The earlier checked composition obstruction and its status record remain attached to the older definition. |
| 07 — Equality and one variable | Combined with entry 08 into the standard-control paper: normal forms, finite zeros, principal kernels, reserve estimates and the simultaneous sign/certificate algorithm. |
| 08 — Multivariate fragments | Combined with entry 07: exact arithmetic hypotheses, finite-degree kernels, complete word arithmetic, graph assembly, common-head/balanced/single-core fragments and source consequences. |
| 09 — Source expressivity | Functional-input weak/strict hardness, including the unchanged-standard-control case, is in the main numerical paper. Its other useful content is consolidated in the source-expressivity paper, with the source diagnostics from entry 05. |
| 10 — Descent and modular counts | Rewritten as the modular paper, including local foundations and a full proof of the complete residue-profile observer. |

Repeated surveys, obsolete statements of what the selected-control proof still
needs, and a motivational analogy with a separate binary counting problem are
not promoted into new mathematical dependencies. They remain accessible in
the historical editions. No earlier PDF, mathematical TeX source, repair
certificate, checked counterexample or formalization file is deleted.

## Corrections and scope clarifications

The repaired scalar partial inequality is weak, and the bounded-norm proof
uses the original abstraction multiplier. Literal parsing is a parameter of
the canonical object. The source companion preserves these repairs and
corrects its ground-transport reserve argument for arbitrary admitted
bracketing policies. Its appendix exhibits the positive coordinate 204
under one policy and 184 under another.

The merged standard-control paper corrects a strict range bound to a
nonstrict one, and states the finite graph-case split that establishes the
word theorem's domain premises. Its closed existential theorem does not
silently become quantifier elimination with free parameters. The full
published arithmetic theorem is used only where its precise hypotheses
have been verified.

The modular paper distinguishes an adjacent-input surrogate from the actual
norm orbit, includes the finite coefficient in its transfer notation, and
makes finite-field coefficients explicit in its cycle claims. The complete
residue profile contains every pole and both transitions. An unbounded
residue-tuple period gives a full-state obstruction, not a scalar
nonperiodicity theorem.

## Exact decision boundaries

The main positive theorem chooses an admissible control and can preserve any
prescribed finite prefix of the original example. The source companion
constructs other admissible controls, also preserving any finite prefix and
differing from the example by at most one, for which ground weak/strict
comparison is Pi^0_1-complete. These statements concern different functions.

The unrestricted all-ground order problem for the unchanged displayed control
remains separate. Universal identity, one shared ground input, polynomial
heads and the stated certified fragments have their own positive results.
Functional free inputs already give weak/strict undecidability for the
unchanged standard control, as stated explicitly in the main paper's
Corollary 9.4; that reduction does not use the selected controls' residue tables.
Functional-input equality hardness and a general alternating polynomial-collapse
arithmetic theory are not asserted. The modular first-block coefficient is
not proved equivalent to complete canonical comparison.

## Formalization and document verification

All 167 numbered statements of the current five-paper set now have
source-matched Lean acceptance records in the
[current register](formalization/CURRENT-COMPARISON-TARGETS.json). These
focused checks include the final Paper 16 accessibility and height package
and Paper 17 supplied-policy uniformity. They do not claim a full-root/CI
build or certify every unnumbered prose step. The earlier programme has its
separate 189-statement register; its count is not added to this one.
A checked supplier must be matched to the exact definitions, domain and
control before reuse. The [prose reconciliation](PROSE-LEAN-RECONCILIATION-2026-11-29.md)
records which known discrepancies were already corrected and the two
additional prose repairs made on 29 November.

The new papers are hand-proof expositions prepared with AI assistance.
The new standard-control closed assembly, source-policy exposition and
complete-profile additions are not certified merely by their editorial
integration. Each bundle records its own standalone build, embedded fonts,
page inspection and hashes. Those checks establish document preparation,
not independent human mathematical verification or historical priority.
