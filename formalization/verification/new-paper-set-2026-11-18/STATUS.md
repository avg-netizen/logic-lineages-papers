# Current comparison formalization status

The current source-exact register is **167 checked and 0 pending out of 167**,
completed on 29 November 2026. The final original Paper 16 arithmetic
accessibility, upper bound, effective height and full main statement passed
native checking with only standard Lean axioms. All original statement text,
labels, locations and manuscript source pins remain unchanged.

See the [final acceptance evidence](../two-sol-resumed-2026-11-28/root/FINAL-ACCEPTANCE-EVIDENCE.json)
and [register validation](../two-sol-resumed-2026-11-28/root/FINAL-REGISTER-VALIDATION.json).
The historical 189-statement register remains separate. The earlier
[reconciliation review](../reconciliation-2026-11-24/REVIEW.md) is preserved as history.
No full-root or CI build is claimed.

The entries below are historical round notes; their counts are as of the
original rounds.

## Round 6 of the local Fable-pair continuation, 23 November (paused)

Supporting records now end at **1494**; the register is unchanged at 162 checked and 5 pending. The five named hypotheses behind the pending Paper 16 statements are now four: an actual collapse built from the printed definitions satisfies the tower hypotheses outright, and the main statement is compiled on it. The calibration of the tower composites against that collapse is proved for n = 0, 1, 2, with the level invariant for the next case; the general case is a formalization of the cited Simmons results. Inside the ID₁ calculus, J is closed under multiset union and I(q) gives J({q}), conditional on named arithmetic premises; the presentation programs being existence witnesses is identified as the obstacle to deriving those premises. [Handoff](../local-fable-pair-2026-11-23-round6/HANDOFF.md) · [actual collapse](accepted/1486-p16-actual-collapse-tower-hypotheses.json) · [main on actual data](accepted/1488-p16-actual-collapse-main.json) · [calibration at two](accepted/1491-p16-calibration-at-two.json)

## Third GitHub continuation, 22 November (checked and paused)

Paper 16 `thm:iteration` is adopted as #1478 using its previously compiled exact
native endpoint and a completed source/evidence check, without redundant replay.
`lem:realization` is adopted as #1483 through a separately frozen and checked
conjunction of the old realization closures, the new structural typed-lambda
fundamental theorem, and finite-chain transport. The structural proof covers
arbitrary nested binders, exact native syntax/substitution, and full set-function
semantics; realizing constants and variable environments are its standard
interpretation premises, and lambda-body realization is derived by induction.
No manuscript wording was changed.

Supporting #1479 proves the actual ordinal index sequence beginning `0, 1, Ω`,
its strict cofinality and least-fixed-point endpoint. Supporting #1480 provides
the seven structural-lambda endpoints. Supporting #1481/#1482 provide seven
checked internal finite-membership and grammar-codomain endpoints, retaining
their explicit finite numerical and calibration hypotheses. All mathematical
gates have completed: **14 new Lean files**, **23 new exact checked aliases**,
and **six records #1478–#1483**, with two numbered adoptions and four supporting
packets. Portable receipts/logs, freeze and acceptance audits, and the empty
queue/process closeout are complete; the local run policy is paused.

The five remaining numbered statements are `lem:arithmetic-accessibility`,
`thm:upper`, `lem:tower-cofinality`, `thm:height`, and `thm:main`, all in Paper 16.
The internal accessibility supplier, ID₁ norm theorem, intended collapse and
coefficient norm, ordinal calibration, epsilon endpoint bridge, and BH
identification remain separate obligations. Finite grammar rules do not provide
unrestricted all-type inversion or a refitted installed tuple. The combined
conditional main theorem retains exactly its five named hypotheses.
[Current handoff](../github-continuation-2026-11-22-round3/HANDOFF.md) ·
[Iteration](accepted/1478-p16-thm-iteration.json) ·
[Complete realization](historical-numbered/1483-p16-lem-realization.json) ·
[Lambda source review](../github-continuation-2026-11-22-round3/ordinal-frontier/TYPED-LAMBDA-SOURCE-REVIEW.md) ·
[Actual Ω indices](accepted/1479-p16-actual-omega-index-tower.json)

Earlier dated sections retain their historical counts and frontiers.

## GitHub continuation after rounds 3–5, 22 November (checked and paused)

Supporting records now end at **1477**. Four new packets provide **16 exact
checked endpoints**: the uniform accessibility input and explicit cofinal family
now coexist in one conditional main theorem; the literal tower family has a
primitive-recursive generator calibrated to its existing syntax code; and the
coded family is retained in the combined main conclusion. The original numeric
type test also has unbounded valid codes, proving that no finite refitted checker
can satisfy `ActualTypeGuard` or occupy that slot in an accepted installed tuple.
The code theorem and type obstruction are unconditional; the conditional main
theorem retains its five named hypotheses. The register stays at 160 checked and
7 pending, with no manuscript change or numbered promotion.
[Handoff](../github-continuation-2026-11-22-round2/HANDOFF.md) ·
[Fetched-work review](../github-continuation-2026-11-22-round2/FETCHED-REVIEW.md) ·
[Tower code](accepted/1476-p16-primitive-recursive-tower-code.json) ·
[Type boundary](accepted/1475-p16-refitted-type-boundary.json) ·
[Coded uniform main](accepted/1477-p16-uniform-coded-effective-main.json)

## Round 5 of the local Fable-pair continuation, 22/23 November (paused)

Supporting records now end at **1473**; the register is unchanged at 160 checked and 7 pending. The conditional Paper 16 statements were tightened: item 6 of `thm:main` now carries the explicit cofinal family of tower terms, `thm:upper` takes the uniform internal accessibility sentence rather than one atom per address, the abstract tower hypotheses are shown consistent by a toy model, and the height is confirmed to range over exactly the printed relation's field. The complete list of what the four literature-dependent statements assume is five named hypotheses. [Handoff](../local-fable-pair-2026-11-22-round5/HANDOFF.md) · [main, effective](accepted/1471-p16-conditional-main-effective.json) · [upper, uniform](accepted/1472-p16-conditional-upper-uniform.json)

## Round 4 of the local Fable-pair continuation, 22 November (paused)

Supporting records now end at **1467**; the register is unchanged at 160 checked and 7 pending. The paper's own arguments for Paper 16 `lem:tower-cofinality`, `thm:height`, `thm:upper` and `thm:main` are compiled conditionally: each result cited from Simmons or Pohlers, and the internal accessibility statement, is an explicit named hypothesis over abstract data, and everything else is checked. These do not promote any numbered statement, because the cited objects have no definitions in the repository. [Handoff](../local-fable-pair-2026-11-22-round4/HANDOFF.md) · [tower cofinality](accepted/1463-p16-conditional-tower-cofinality.json) · [height](accepted/1465-p16-conditional-height.json) · [upper bound](accepted/1466-p16-conditional-upper.json) · [main](accepted/1467-p16-conditional-main.json)

## Round 3 of the local Fable-pair continuation, 22 November (paused)

Supporting records now end at **1462**. Every construction that is Paper 16's own is compiled on module-system copies of the native files: iteration, realization with its finite-chain and abstraction-rule sentences, the native arithmetic realizers, every tower term and the tower sequence of (D), and the chain from the confined rank of a term to the least stage of the tagged operator. `thm:iteration` is ready for promotion; `lem:realization` waits on the wording of its last sentence. The other pending statements need the internal ID₁ accessibility proof or external results of Simmons and Pohlers that have no definitions in the repository. [Handoff](../local-fable-pair-2026-11-22-round3/HANDOFF.md) · [tower sequence](accepted/1462-p16-native-tower-sequence.json) · [rank chain](accepted/1460-p16-confined-rank-below-tagged-stage-norm.json)

## Paper 17 complete, 22 November

The owner promoted `thm:main` on the strengthened comparator `UniformMainComparison`, proved with no hypothesis and checked against the printed theorem by the external round-2 review. Paper 17 is at 33 of 33. The seven pending statements are all in Paper 16. [thm:main](accepted/1451-p17-thm-main.json) · [review](../github-round2-review-2026-11-22/P17-UNIFORMITY-REVIEW.md)

## Independent review of round 2, 22 November

The source review of `1cd1734fe` finds no material mismatch in Paper 17's strengthened
`UniformMainComparison`: the supplied policy program and near-control parameter are genuine runtime
inputs, with valid-program termination and the original comparison semantics. Paper 16's native
iteration statement matches the printed scope, and the fixed-point structural correction is
supported by its four comparator conjuncts. The broader lambda fundamental-lemma sentence still
exceeds the proved abstraction rule, so `lem:realization` remains pending. No numbered status is
changed by this review; #1445 and #1446 are ready for promotion decisions. Application summaries now
state the shared-context reports and the arbitrary-type-program codomain premise. Historical
source-map/manifest snapshots were restored at their exact recorded hashes.
[Review and evidence](../github-round2-review-2026-11-22/REVIEW.md)

## Round 2 of the local Fable-pair continuation, 22 November (paused)

Supporting records now end at **1448**, with numbered acceptances #1435, #1436 and #1449. Paper 16 `lem:structural-interpretation` is promoted: the owner applied the recorded fixed-point correction to `decision.tex`, and the corrected lemma is the conjunction of four accepted statements. Paper 17 `thm:main` has a strengthened comparator, uniform in a supplied policy program and in the near-control parameter, proved with no hypothesis; its independent source review is now complete and promotion remains a register decision. The native Paper 16 statements for iteration, realization and ranks compiled for the first time, on module-system copies of the legacy native files that remove an import-footprint memory stop; they are candidates for `thm:iteration` and `lem:realization`, not promoted. [Handoff](../local-fable-pair-2026-11-22-round2/HANDOFF.md) · [structural interpretation](historical-numbered/1449-p16-lem-structural-interpretation.json) · [uniform main comparison](accepted/1445-p17-uniform-main-comparison.json) · [native iteration](accepted/1446-p16-native-iteration-on-module-copies.json) · [Paper 16 gap map](../local-fable-pair-2026-11-22-round2/opusB/P16-GAP-MAP.md)

## Promotion of two Paper 17 statements, 22 November

The owner promoted `thm:arithmetic` and `thm:ground` after an external source check found no material mismatch between their comparators and the printed statements. Paper 17 is at 32 of 33; `thm:main` stays pending because the same check found its comparator lacks the printed uniformity in a supplied policy program, and a strengthened comparator is frozen and in progress. [thm:arithmetic](accepted/1435-p17-thm-arithmetic.json) · [thm:ground](accepted/1436-p17-thm-ground.json) · [source check](../github-continuation-2026-11-22/p17/CORRESPONDENCE-REVIEW.md) · [strengthened main target](../local-fable-pair-2026-11-22-round2/root/UNIFORM-MAIN-SOURCE-MAP.md)

## Local Fable-pair round, 22 November (paused)

Supporting records now end at **1429**; the numbered register is unchanged at 156 checked and 11 pending. Paper 17: the callback contract, an executable-order supplier, the raw emission program and its computability are all checked, and comparators for the three pending statements are proved with no hypothesis — closed-block decision, all-ground-free-variable comparison, and the comparison classification. None is promoted: the three comparators are new this round and their correspondence to the printed statements awaits the owner's decision. Paper 16: opposite paired exchanges give one common successful least at the applications, and over a measured exchange the application least is constant on a function's whole reached pool and depends only on the function's least representative; the installed directed exchange lacks the measure guard this needs. [Handoff](../local-fable-pair-2026-11-22/HANDOFF.md) · [closed-block decision](accepted/1418-p17-closed-block-decision.json) · [ground comparison](accepted/1428-p17-ground-comparison.json) · [main comparison](accepted/1429-p17-main-comparison.json) · [class-level application](accepted/1422-p16-measured-class-application.json)

## Current 21 November continuation

The user paused the three formalization lanes after the current round. Supporting records end at **883**. The installed Paper 16 application still requires genuine own-cover occurrences of applications of admitted functions, together with the two type guards and argument-window acceptance. The actual grammar recursion now supplies membership at its next stage. Paper 17 now identifies the exact complement of the maximal class and the resulting signed constant shift on the original count occurrences. [guarded matching installation](accepted/880-guarded-matching-installation.json) · [original grammar applications](accepted/881-original-grammar-applications.json) · [original recursive grammar stage](accepted/882-original-recursive-grammar-stage.json) · [actual zero class complement and shift](accepted/883-actual-zero-class-complement-and-shift.json)

Paper 16 now transfers a successful application backward along a whole positive function path and constructs the earlier application value and a positive codomain certificate. The proof applies to the same reinstalled positive and application programs under the original formation condition. Paper 17 recombines the zero-class residual without changing its signed value and identifies the exact weighted coefficient of the largest class in the finite ranked row. [Installed function-path transfer](accepted/873-installed-intrinsic-path.json) · [Full signed recombination](accepted/860-zero-class-recombined.json) · [Ranked source class](accepted/874-actual-ranked-zero-class.json)

Paper 16 transports a successful application result to a selected function representative, assuming the parent window and cover reports at each function exchange. Lean also verifies that equal function measures give equal measures on applications to the same argument. Paper 17 preserves the signed value when removing a zero leading class, keeping the short-prefix correction, and transfers the surviving prefix cohort to its least original rank. [Representative application](accepted/856-representative-application.json) · [Application measure](accepted/858-aux-measure-open.json) · [Zero-class replacement](accepted/857-zero-class-replacement.json) · [Prefix cohort](accepted/859-zero-class-cohort.json)

Paper 16’s reinstalled scalar now recognizes both endpoints of every accepted positive edge. The physical recursive exchange lifts an accepted function exchange through an unchanged argument. Its guarded version still requires equality of the two actual parent cover outputs. Paper 17 aligns the actual reads of ordinary and count occurrences in one signed row and identifies a largest full value when the greatest raw coordinate contributes a nonlinear term. [Installed scalar](accepted/844-p16-physical-scalar-installation.json) · [Guarded application lift](accepted/848-p16-physical-paired-cover-guarded-function-exchange.json) · [Actual mixed-row annotations](accepted/845-p17-actual-mixed-leading-annotations.json)

Paper 16 now proves inside ID₁ that an accepted exchange supplies successful minima at both endpoints, and that they agree. Induction over actual finite rounds then proves that whenever the covered least program returns a value, running it on that value returns the same value. Paper 17 has projected one sorted high-field comparison with the original lower read held fixed and an explicit strict-order guard on the varying coordinate. [Installed edge values](accepted/832-p16-installed-equal-existing-leasts-on-an-edge.json) · [Open idempotence](accepted/835-p16-open-idempotence-of-successful-covered-least.json) · [Sorted high-field projection](accepted/837-p17-one-sorted-high-field-source-projection.json)

Paper 16 now transports an existing packed least value across a single paired exchange whenever the target seed occurs in its own cover. The proof recovers the target context and minimum internally. The paired exchange matches the original finite head table; the calibrated installation also carries its original application and positive path programs. Paper 17 has obtained the actual high-field comparison and tied lower read at the emitted packet, and proved the selected-control image and logarithmic error bounds used by the next projection. [Packed least domain](accepted/825-p16-open-domain-of-packed-least.json) · [Single-edge transport](accepted/826-p16-exchange-transports-existing-least.json) · [Application installation](accepted/824-p16-installed-single-edge-least-equality.json) · [High comparison](accepted/827-p17-actual-high-field-comparison.json) · [Image bounds](accepted/829-p17-source-nonlinear-image-bounds.json)

Paper 16 now derives the order of two successful installed minima from a single accepted edge. The proof recovers both original seed memberships and equality of the physical vertex covers internally. Opposite accepted edges give equality of minima. Paper 17 has checked the three inverse comparison rows on the original positive greatest coordinate. [Installed adjacent minima](accepted/818-p16-adjacent-minimum.json) · [Seed membership](accepted/817-p16-packed-seed-presence.json) · [Inverse comparison rows](accepted/816-actual-inverse-comparison-prepared-linear-rows.json)

The retained-predecessor rule now passes Lean. The finite-round cutoff, closure of the actual members list, and both window guards for an accepted positive path are proved for the physical installation. For two seeds, mutual reachability at the stated vertex covers makes their successful packed minima equal. Paper 17 has checked finite low strips for heterogeneous signed matrices at a common raw coordinate, preserving all ordered read results and the guard on both test polarities. [Retained predecessor](accepted/808-actual-retained-scan-and-predecessor.json) · [Two-seed comparison](accepted/810-physical-two-seed-minimum-comparison.json) · [Installed directed laws](accepted/811-installed-open-directed-laws.json) · [Heterogeneous low strips](accepted/812-heterogeneous-finite-low-strips.json)

Paper 16 now bounds the packed minimum by any accepted one-step successor in its actual seed cover. Its internal induction includes every round in a pass-closed upper list containing the seed, conditional on the retained-predecessor rule. Paper 17 proves the shared affine/collapse graph and transports both polarities of a signed row test through a successful coordinate slice, with undefined inputs excluded. [Packed minimum](accepted/803-actual-minimum-successor-in-seed-cover.json) · [Round induction](accepted/805-prefixed-rounds.json) · [Shared affine and collapse outputs](accepted/804-affine-collapse-graph-composition.json) · [Guarded row tests](accepted/806-guarded-signed-row-tests.json)

Paper 16 proves by induction inside the calculus that the original rounds stabilize at the length of the supplied vertex list. The proof counts uncovered occurrences, including duplicates. Replaying the original strict-decrease theorem leaves one premise for closure of the computed members list under directed edges: the retained-predecessor rule. Paper 17 has checked the natural affine gate, the optional half graph, and the affordable nonzero-limit fixed-head collapse with its guard outside negation. [Actual length cutoff](accepted/800-actual-all-fuel-and-length-cutoff.json) · [Computed members closure](accepted/801-actual-computed-members-edge-closure.json) · [Natural affine gate](accepted/798-single-natural-affine-gate.json) · [Optional half](accepted/794-actual-natural-half-graph.json) · [Fixed-head collapse](accepted/799-actual-guarded-fixed-head-collapse.json)

Paper 16 proves that a round with no drop in the uncovered count is closed under every accepted edge to an original vertex, using the original strict-decrease theorem as a premise. The directed scan preserves inclusion of seen lists. Propagating stability to the next round also uses the retained-predecessor rule. Paper 17 proves exact signed value preservation for a successful low-coordinate slice, including equality and weak and strict comparison with zero. [Round alternative](accepted/791-actual-round-alternative.json) · [Round stability](accepted/793-authentic-adjacent-stability.json) · [Signed slice value](accepted/792-signed-row-slice-value.json)

Paper 17 now eliminates one shared raw variable from a finite conjunction of signed congruences. Every row uses the same witness, with a common cutoff between the low and high cases. The other used ranks retain their high-tail conditions. Paper 16 proves actual seed persistence and the minimum’s order bound from a seed occurrence. Recovering that occurrence from minimum success alone still depends on the retained-predecessor rule. The physical membership and length programs match the earlier finite-potential programs definitionally. [Joint signed-matrix projection](accepted/789-joint-unrestricted-coordinate-signed-matrix.json) · [Seed bound](accepted/783-open-packed-minimum-compared-to-cover-seed.json) · [Conditional seed recovery](accepted/787-physical-packed-least-seed-origin.json) · [Finite potential](accepted/790-literal-round-membership-and-finite-potential.json)

Paper 16 proves inside the calculus that scanning succeeds exactly when a member of the same seen list equals the candidate or has an accepted edge to it. It also proves that the filter retains every scanned input member. Paper 17 combines the low and high branches for one original coordinate of a signed congruence, with all other used ranks on their specified tails. Multiple original rows can now share one table of names while keeping each row’s original reads and bounds. [Directed scan](accepted/780-p16-open-scan-witness.json) · [Filter retention](accepted/777-every-scanned-input-member-is-retained.json) · [One-coordinate projection](accepted/776-low-high-unrestricted-one-coordinate-signed-row-projection.json) · [Shared names](accepted/778-common-layout-emits-original-unpadded-row.json)

Paper 17 now emits and verifies one signed congruence across multiple original ranks. The generated names are tied to the original rank valuation, and the proof covers all assignments above the common tail. The open Paper 16 calculus proves that a successful packed minimum is bounded above by every member of its computed pool. [Multirank emitted row](accepted/771-paper17-emitted-multirank-named-residue-row.json) · [Packed minimum bound](accepted/768-actual-open-packed-least-lower-bound.json)

Paper 16’s packed least program now has an open proof that each successful candidate belongs to the original finite cover on the same seed. The proof applies to the very same cover, exchange and window programs installed in the typed raw step, positive checker and application tuple. The actual minimum update selects a strictly smaller offered head and retains the earlier result on ties. Paper 17 emits the signed same-rank residue row on its sufficient tail and enumerates every value below a supplied bound on one original coordinate of an unprepared row. [Installed cover occurrence](accepted/765-installed-unconditional-original-cover-occurrence.json) · [Filter inclusion](accepted/764-original-open-filter-member-inclusion.json) · [Ordered update](accepted/761-open-ordered-minimum-update.json) · [Emitted residue row](accepted/759-actual-emitted-signed-same-rank-residue-row.json) · [Low-coordinate slices](accepted/763-all-low-coordinate-slices-of-unprepared-row.json)

The owner register records 156 checked and 11 pending of 167. The fetched checkpoint includes supporting records through #749 and retains the recorded scope qualifications on #699–704. This continuation publishes supporting evidence under the current release. The original selected cover now passes native Lean with the pinned local Mathlib cache, including the option and ordered scratch-list interpretations. [Current control](../local-three-agent-continuation-2026-11-21/CONTROL.json) · [Selected cover](accepted/750-actual-selected-cover-to-scratch.json)


Paper 16 now selects one actual cover for all settings and, at each setting, fixes the actual exchange and window programs. The resulting packed program computes the complete original optional least value on every numerical context, type and seed. Paper 17 now has a corrected count-congruence row combining its exact code, shape and support, and guarded semantics. [Selected packed least](accepted/752-original-selected-physical-packed-least.json) · [Guarded count row](accepted/751-corrected-guarded-count-row.json)


The original typed raw checker and guarded application now share the same physical least program, with the original window validator also shared by reduction and exchange. The full positive body, its callbacks and proof rules were rebuilt and checked on that syntax. The remaining open matching derivation still requires occurrence and certificate transport. Paper 17 also certifies the original ordinary operand and its actual value at one shared residue. [Installed physical least](accepted/754-physical-least-typed-raw-guarded-application-tuple.json) · [Ordinary residue operand](accepted/753-actual-ordinary-residue-operand.json)

## Paper 16 frontier at the 20 November pause

**Paused after the 20 November round.** Paper 16 remains at **30 checked of 38**. The final round verified exact direct reducts at canonical variables and bottoms, the internal implication from typed computability to accessibility under explicit object-language premises, and the interpretation of the fresh-variable witnesses in the standard natural numbers. Uniform internal arithmetic matching, the fresh-variable proof rules and the Bachmann–Howard bound remain open. [Final evidence and resumption handoff](../local-three-agent-continuation-2026-11-19/PAUSED-HANDOFF-2026-11-20.md)

For each tuple of five numerals, the chosen ID₁ programs now yield a finite proof of the backward certificate-matching implication. The proof constructs the earlier application result and its path certificate when both input checks succeed. If either check fails, uniqueness of its arithmetic output refutes the antecedent inside the calculus. A single proof with five free terms remains open. Scalar least induction also proves accessibility of a function from accessibility of its application, conditional on the forward arithmetic rule. [Accessibility pullback](accepted/599-internal-canonical-application-accessibility-pullback.json) · [Original checker matching](accepted/602-original-canonical-numerical-matching.json) · [Direct-edge program](accepted/604-original-full-address-single-class-edge-program.json) · [Numeral derivations](accepted/606-concrete-internal-numeral-certificate-matching.json)

The five programs can now be chosen together. The graph for canonical application has the original numerical values on all inputs, and inside ID₁ an accepted application proves equality of its result with any other accepted result and supplies both scalar input carriers. The numerical forward and backward matching constructions preserve the actual positive certificate and its lexical context. The open-term arithmetic proof that these constructions preserve acceptance remains outstanding. [Backward matcher](accepted/591-concrete-backward-matching-program.json) · [Forward match](accepted/594-concrete-forward-application-match.json) · [Internal graph and carriers](accepted/596-concrete-guarded-application-calculus.json) · [Fresh variable](accepted/597-same-context-free-variable-address.json)

The ID₁ calculus now proves the introduction and elimination rules for arrow computability on arbitrary open terms. Its downward type induction reduces to one arithmetic obligation: given a positive edge from f to g and an application of g, produce an application of f to the same argument and a positive edge between the two results. The raw and class-hop certificate transforms have been checked on the original relations. [Internal arrow rules](accepted/582-internal-computability-application-rules.json) · [Canonical hop](accepted/583-canonical-class-application-hop.json) · [Downward induction](accepted/585-internal-type-induction-downward.json)

The full external computability argument now covers every admitted numbered auxiliary. Every actual canonical quotient-class address belongs to the external scalar least predicate. The source proof uses typed substitution, neutral and lambda computability, four-coordinate constructor induction and structural induction. [Constructor theorem](accepted/486-external-all-constructors-computable.json) · [Structural theorem](accepted/487-external-all-actual-addresses-accessible.json) · [Proof record](paper16/recovery-nov19/NUMBERED-WINDOW-EXTERNAL-COMPUTABILITY-LOCAL-PROGRESS.md)

The original confined strict comparison is well founded. The proof keeps the initial type window fixed along every positive simulation path. The upper theorem’s ordinal bound and the internal ID₁ proof of arithmetic accessibility remain open. [Fixed-window simulation](accepted/488-fixed-window-confined-simulation.json) · [Well-foundedness](accepted/489-actual-confined-strict-well-foundedness.json)

The concrete polynomial pairing and its full optional decoder now have primitive-recursive programs and verified equalities to the original functions. The combined legacy alias reached the fixed 1536 MiB import limit. The lower-bound work has checked the native iterator and its strict steps, closed application and beta contraction, and the three indexed-carrier edges in the original closed subtype. [Arithmetic program evidence](accepted/495-actual-pair-functions-and-pr-programs.json) · [Native beta](accepted/496-closed-native-beta-transfer.json) · [Native indexed carrier](accepted/497-native-indexed-carrier-subtype.json)

The ordered field-list and tagged-node codecs now have four checked primitive-recursive programs, with full-function calibration on their original domains. The lower lane has checked generic realization closure and transfinite iteration over the whole countable strict prefix for arbitrary functions. The original native specialization remains a separate Lean dependency. [Codec calibration](accepted/499-original-ordered-field-node-codec.json) · [Four programs](accepted/500-ordered-field-tagged-node-programs.json) · [Ordinal realization](accepted/498-ordinal-realization-closure.json) · [Iteration](accepted/501-countable-orbits-and-indexed-iteration.json)

The original multiset domain and supplied direct-replacement checker now have a program construction from the scalar address and positive-path checks. Their all-input comparison includes duplicate occurrences, malformed witnesses and the original dominator/certificate order. The type, binder stack and candidate class-address parsers also have exact programs. The later scalar program discharges canonicality. This construction took the raw-step checker as input, which the later eight-rule proof supplies. [Multiset comparison](accepted/502-original-multiset-checker-values.json) · [Program construction](accepted/504-conditional-direct-checker-programs.json) · [Address program](accepted/507-type-context-address-programs.json)

The finite class-cover program now returns the original ordered list selected by the source term’s own constructor count and largest numeral, and rejects malformed source codes. The later contextual-exchange and lexical programs discharge the dependencies of the least primary class program. The ordinal lane has verified the fixed-window edge map and the rank equality for a predecessor-closed restriction. The combined source-specific rank inequality still awaits native checking. [Exact cover](accepted/519-original-source-selected-finite-cover.json) · [Cover program](accepted/520-source-selected-cover-program.json) · [Fixed-window map](accepted/521-confined-fixed-window-rank-map.json) · [Rank restriction](accepted/522-ordinal-rank-predecessor-closed-restriction.json)

The generic realization construction covers all nine arithmetic operators, including the least epsilon above the input. The literal native iterator and arithmetic reductions support that construction. The full native specialization still exceeds the measured import budget. [Arithmetic realization](accepted/518-ordinal-arithmetic-realization-composition.json) · [Native reductions](accepted/512-native-one-pow-fix-next-beta.json) · [Measured blocker](paper16/recovery-nov19/NATIVE-ORDINAL-INTEGRATION-BLOCKER.md)

The complete original scalar address checker now has an unconditional unary primitive-recursive program for each fixed signature and type window. The ternary least-representative program accepts every finite context and candidate code. Both include rejection of malformed inputs. The positive-path construction verifies the supplied nonempty ordered witness and both endpoint contexts. The later eight-rule proof supplies its original raw-step checker. The object-language ID₁ inductions and Bachmann–Howard bound remain open. [Original scalar function](accepted/536-entire-original-scalar-address-function.json) · [Scalar and least programs](accepted/538-scalar-and-least-programs.json) · [Positive-path programs](accepted/537-original-positive-path-programs.json)

The four numerical checkers agree with the original scalar-address, multiset-domain, positive-path and direct-multiset checks on every input. Lean checked the original eight raw rules and their recursive witness contexts, including both endpoints, ordered certificate data and malformed inputs. Both unary domains and both ternary certificate checks now have independently verified primitive-recursive programs. The same programs now accept the presentation’s two- and four-coordinate inputs, with the certificate and destination in their required positions. Formula interpretation is proved below. The internal all-terms derivation remains open. [Original functions](accepted/560-four-unconditional-original-checkers.json) · [Four program witnesses](accepted/563-four-unconditional-checker-programs.json) · [Presentation coordinates](accepted/564-checker-presentation-coordinates.json) · [Binder programs](accepted/561-binder-root-programs.json) · [Dispatcher](accepted/562-root-dispatch-program.json)

The four checker programs now instantiate the retained positive arithmetic formula. Lean verified its standard-natural interpretation for every predicate and every numeral, and identified the standard least predicate for the same program tuple. At any actual signature and closed type window, the all-terms sentence is true in that model by the external structural computability proof. The combined source-only convenience alias reached the 512 MiB import cap. Both premises and the implication to its exact target passed separately. [Concrete formula](accepted/567-four-program-concrete-formula-interpretation.json) · [Least model](accepted/569-four-program-standard-least-model.json) · [Original comparison](accepted/570-original-tagged-operator-formula-clauses.json) · [Logical cut](accepted/572-original-least-sentence-comparison.json) · [Admitted scalar truth](accepted/573-original-all-admitted-in-tagged-least.json)

The source-specific ID₁ calculus now has derivations of both accessibility equations (A) on arbitrary open terms, with carrier extraction, successor and supplied-certificate closure, and introduction. The ordinary first-order computability formula (T) now uses the checked canonical quotient application graph at every arrow type. On every actual typed input its standard reading equals the original quotient computability predicate. The internal proof that every admitted term is computable and the Bachmann–Howard bound remain open. [Internal equations](accepted/571-original-internal-accessibility-equations.json) · [Application programs](accepted/574-canonical-application-programs.json) · [Formula (T)](accepted/578-concrete-application-computability-formulas.json) · [Typed class calibration](accepted/579-original-typed-class-computability-formulas.json)

## Current numbered statements checked

- Paper 19 now has all 21 numbered statements checked. The whole-head graph for an arbitrary paid certificate passed the exact eight-alias gate, including literal uniform compiler effectivity. [Acceptance 464](accepted/464-actual-paid-head-graph.json) · [Independent source review](paper19/sol-review-2026-11-19/PAPER19-HEAD-GRAPH-INDEPENDENT-REVIEW.md)

- Paper19 counter-bound characterization, fixed perturbed-control hardness,
  supplied-source attainment at unchanged Phi and absolute observer
  (417–420), with separate full fresh gates and independent exact evidence.

- Paper16 `thm:adequacy` and `thm:decide`: exact least-fixed-point
  interpretation and executable weak/strict/confined decision (415–416).
  The independently checked stagewise/fixed-point route does not validate
  the false arbitrary-family structural-interpretation clause.

- Paper16 `lem:indexed-carrier`: all three literal original carrier
  comparisons (packet411); supporting completeness only in412.

- Paper18 `m:thm:common` and `m:thm:balanced`: complete original certified
  pointwise/quantified comparisons (packets409–410), independently verified
  975/1017-module gates. Paper18 numbered inventory is now50/50 checked;
  this does not imply a full-root build or full II5 collection completion.

- Paper16 `thm:rpo` and `lem:carrier`: exact ranked multiset restriction
  (including ground variables) and literal native carrier, fresh cloud core
  gates/current-artifact independent review (packets406–407). Packet408
  adds only the unchanged strict marking-fields supporting law.

- Paper18 `m:thm:snyatkov`: actual computable complete original-source first-order
  decision at literal Phi, arbitrary quantifier alternation, with fresh six-alias
  805-module gate and independent current-artifact review (packet405).

- Paper17 `cor:standard-functional-hardness`: complete unchanged-Phi weak/strict
  undecidability, internal2 finite queries and internal3 single query, actual
  unrestricted source domains and closed supplier contradiction (packet404,
  fresh 968-module cloud gate and independent review).

- Paper19 `cor:ground-equivalence`: both computable many-one reductions
  between universal weak and strict comparison on all actual ground sources,
  with literal code calibration and an explicit linear DAG budget (packet399).

- Paper19 `thm:compiler`: complete computable strict and weak comparison
  construction with literal output calibration, exact code domain, both iff
  clauses at every source-growth control and policy, valuation retention,
  ground context and explicit polynomial budgets (packet392, 458 modules).

- Paper16 `lem:operator`: complete monotone endomap of the retained coherent
  families at the literal ordinary-input inventory, explicit finite
  stabilization from bottom and leastness among retained fixed points
  (packet383, local continuation; all twelve builder contracts and the
  source-lookup companion in the same 197-module gate).

- Paper18 `u:thm:adjacent`: complete cross-mass strict-input separation
  with exact threshold and actual packed-state/norm accounting.

- Paper20 `thm:greedy` and `lem:saturation`: fresh complete source
  optimized greedy algorithm/effectivity and both actual saturation clauses.

- Paper18 `u:lem:direct`: actual uniform direct kernel growth and the
  complete entire-domain upper bound, with genuine source-domain proofs.

- Paper20 `prop:complete`: actual complete-event count and norm-orbit
  identities for arbitrary increasing inflationary controls.

- Paper18 `u:lem:reserve`: genuine compiled profile reserve and full
  word/terminal guarantees for arbitrary permanent numerical mass.

- Paper20 `thm:predecessor`: genuine single-predecessor recursion for
  every strictly increasing inflationary control, not only the displayed control.

- Paper18 `u:lem:stage`: actual one-stage reserve, full first-cut trace
  and strict bound without an extra prefix-mass restriction.

- Paper18 `u:lem:peakword`: actual coefficient-one word compiler and
  genuine principal-kernel word domains/endpoints/count decomposition.

- Paper20 `lem:entry`: actual theta entry/prefix/output norms, including
  a genuine concrete state for every permitted input norm.

- Paper17 `lem:tail-growth`: complete all-input selected-control growth
  with actual first-hit/count ordering and both literal permitted controls.

- Paper18 `u:lem:prefix` and `u:lem:counts`: actual compatible-prefix
  splitting/first-finite control and arbitrary ordered-control count monotonicity.

- Paper20 `prop:omega-block`: genuine firststep and complete first-finite
  count/output/retained-prefix trace under the unchanged displayed control.

- Paper18 `u:lem:oneinput`: full effective common-band/root separation
  for finite families, with actual norm/orbit/count and exact peak recovery.

- Paper20 `lem:norm-balls`: actual finite ordinal balls and effective
  enumeration, faithful comparison and norm computation, including zero.

- Paper17 `thm:maximum-predecessor` and `lem:limit-saturation`: fresh
  complete source gates for the optimized greedy algorithm and actual saturation.

- Paper18 `u:lem:cells`: complete effective nonlinear range cells and
  signed-row orientation after actual cancellation and finite-height separation.

- Paper20 `cor:fixed-polynomial-residue`: actual residue formula with
  correct integer subtraction and computed evaluation of every valid small input.

- Paper17 `lem:norm-arithmetic`: fresh complete source alias for actual
  norm-ball operations/effectivity and all printed bounds.

- Paper18 `thm:source-finite`: full actual finite-coefficient source class
  decision and unrestricted-level recursor-free inclusion, arbitrary policy.

- Paper16 `thm:orient`: all five genuine native reduction orientations and
  their complete capturing-context/ordinary-substitution closure.

- Paper20 `thm:transfer`: full actual growing-budget transfer and retained
  prefix trace, with hypotheses only on budgets used before the real cut.

- Paper20 `lem:period`: full elementary partition period via actual
  weighted-state cardinalities and the literal factorial-period formula.

- Paper18 `thm:source-leveltwo`: full arbitrary-policy source comparison
  at genuine internal/subtype level two, via actual correlated graph packages.

- Paper20 `lem:fixed`: actual constant-budget ordinal/partition count,
  including every-state retained-prefix trace through the first finite cut.

- Paper16 `lem:grafting`: complete actual original/named template grafting,
  marked source images and typed-only named substitution bridge retained.

- Paper18 `cor:source-one-name`: full arbitrary-policy one-name Boolean
  comparison over original admissible substitutions, both complete closures.

- Paper20 `lem:growth`: all six source hierarchy clauses, including actual
  variable-seed bounds and every hierarchy value being a power of two.

- Paper20 `thm:envelope`: all three source uniform residue envelopes with
  genuine explicit primitive-recursive witness and tower modular semantics.

- Paper16 `thm:stable`: complete ten-family confined stable pair, actual
  free-variable-derived substitution closure and genuine named capture contexts.

- Paper16 `lem:typesupport-substitution` and `cor:typesupport-stability`:
  exact literal named substitution support and full capturing-context confinement.

- Paper20 `lem:poles`: full geometric higher-pole removal, properness at
  all iterates and genuine Hahn residue evolution, original limits unchanged.

- Paper18 `prop:source-interface`: genuine arbitrary-policy source interface,
  positive closed coordinates, nonzero-limit heads and original-domain semantics.

- Paper16 `lem:structural-stability`: all four original substitution/context
  families, with complete original named-context coverage and actual capture.
- Paper18 `cor:source-equality`: arbitrary computable policy and original
  admissible substitutions, exact raw-source iff and genuine total program.

- Paper20 `lem:observable`: genuine quotient reconstruction and bounded
  polynomial/matrix distinguishing continuations, including empty words.

- Paper20 `thm:observer`: genuine partition-count parity selected by the
  literal initial/output coordinates and reversed matrix product.

- Paper17 `prop:equal-gap`: complete effective selected-control tail trichotomy,
  actual original first-hit comparison and literal total sign/threshold programs.

- Paper20 `lem:matrix`: full literal source matrix update, genuine series
  quotient selection and proper numerator degree, including zero dimensions.


- Paper16 `lem:fv`: complete original weak/strict free-variable containment,
  including arbitrary source marks and genuine full-call/binder support.


- Paper16 `thm:composition`: all four ordinary-endpoint weak/mixed/strict
  composition laws, via actual cut and genuine successful marking transport.


- Paper16 `thm:cut`: complete original ordinary-final cut, with arbitrary marks
  in source/intermediate terms and both actual-count induction hypotheses paid.


- Paper16 `lem:target-macros`: unrestricted target suffix removal, actual
  positional permutation and original-prefix-copy addition, without cut.


- Paper16 `lem:application-covariance`: genuine original full-call covariance,
  using independently derived success and one-way unary-stage calibration.


- Paper20 `lem:bounds`: actual linked root-count/totient estimates, with
  genuine real quotient and exponential inequalities.


- Paper16 `lem:prefix-escape`: full typed original-call/owner-refinement escape,
  with actual output typing derived internally.
- Paper18 `m:thm:existential`: genuine total closed-word decision with all shared
  occurrence domains and the exact source bound-only specialization.
- Paper20 `lem:residue`: actual Laurent residue formulas, including true
  reconstruction and root/derivative hypotheses.


- Paper20 `cor:scalar-profile`: genuine initial simple residues, actual repeated
  Cartier and original base-series constant formula at every permitted iterate.


- Paper16 `lem:two-environments`: complete seven-family actual auxiliary-tree
  covariance, with typed pointwise related maps and finite-image fresh binders.


- Paper18 `f:lem:norm-arithmetic`: actual finite ordinal norm-ball enumeration,
  effective calibrated operations and all printed original-domain norm bounds.

- Paper16 `lem:elementary`: actual ordinary targets, strict-to-weak inclusion
  and reflexivity for every typed signature-valid ordinary term.

- Paper16 `lem:sharp-syntax`: all eight actual refinement syntax families,
  including two-environment substitution and successful full-call reflection,
  without assuming general application associativity or comparison cut.

- Paper16 `lem:conservative`: complete five-family ordinary-target
  elimination through actual refinement and the auxiliary comparison trees.

- Paper16 `lem:extra-compression`: actual occurrence/owner-copy compression
  for unrestricted marked targets, with no composition premise.

- Paper16 `lem:sharp-admissible`: full five-family unrestricted-target
  refinement admissibility, with genuine marked-target reconstruction.

- Paper16 `lem:extended-marking`: both-end marking transport, source-mark
  removal and actual partial-markability reflection without cut/covariance.

- Paper17 `lem:control`: both literal permitted controls, primitive recursion,
  full numerical growth/finite-hierarchy bounds and exact modular potential.
- Paper17 `lem:collapse-estimates` and `thm:single-predecessor`: actual
  parametric ordinal recursion, including concrete selected-control instances.
- Paper17 `cor:closed-evaluation`: genuine computable finite-code search,
  actual first-finite count/norm orbit and collapse equality, including
  literal selected-control instances.
- Paper17 `cor:finite-coefficient`: exact finite coefficient collapse identity
  for all natural k,n, with actual terminal count and selected controls.
- Paper17 `thm:counts`: actual high-head funnel and finite-head counts,
  exact selected-control thresholds and complete signed residue tables.
- Paper17 `prop:entry-residues`: genuine first-entry computation and both
  interval cases at exact thresholds, retaining odd-prefix ceiling correction.
- Paper17 `lem:propagation`: all three actual relative-max propagation rules
  with exact limit/affordability/current-versus-next-budget distinctions.
- Paper17 `lem:gap-input`: computed explicit tails and all three genuine
  entry/count/strict endpoint comparisons, with actual budgets discharged.
- Paper17 `lem:thick`: full actual retained-block separation for arbitrary
  phase states/lower remainders, with primitive-recursive tail, actual
  shared-clock admission and moving-residue successor/limit separation.
- Paper18 `u:thm:identity` and `u:thm:sign`: effective literal normal forms
  with countervaluation, and full two-sort eventual signs on genuine domains.
- Paper18 `u:lem:sparse`: actual-ordinal sparse peaks and full inequalities.
- Paper18 `u:lem:roots`: complete root-peak injectivity.
- Paper18 `u:thm:zeros`: complete effective finite-zero theorem.
- Paper18 `u:cor:boolean`: effective finite Boolean closure with both
  existential and universal decisions on the same positive input.
- Paper18 `m:thm:graphs`: effective correlated polynomial-collapse graph
  translation with actual word domains and source-expression coverage.
- Paper18 `m:cor:polynomial-booleans`: actual effective correlated compiler
  and complete existential/universal Boolean decision on positive originals.
- Paper18 `m:lem:graph-domains`: effective full canonical graph-network
  compilation and existential decision, with common-valuation domains, actual
  programs and fresh independent high-level block coverage.
- Paper18 `m:thm:single-core`: effective finite Presburger sign formulas and
  universal comparison for arbitrary nested positive cores, with original
  shared-variable correlations and genuine joint compiler/decision programs.
- Paper18 `m:lem:endpoints` and `m:lem:head-window`: full actual sparse
  endpoint comparison and strict head windows, including the finite-family
  lexicographic/equality consequences.
- Paper18 `lem:source-polynomial`: every actual direct scalar head of
  literal ground-open original sources with all internal types/subtypes at
  level at most two is a polynomial limit.
- Paper18 `m:lem:growth` and `m:lem:residues`: full literal variable-seed
  hierarchy growth and effective constant residues, including shifted,
  double-exponential and next-input clauses.
- Paper18 `f:lem:collapse-estimates`, `f:lem:limit-saturation` and
  `f:thm:single-predecessor`: full finite-tail/nonfinite estimates, actual
  saturation/joint monotonicity and independently defined max recurrence.
- Paper18 `f:cor:closed-evaluation`: concrete total computable evaluation,
  genuine first-finite path/norm orbit and strict count bound for every
  nonfinite input.
- Paper18 `f:thm:maximum-predecessor`: all four actual maximum/lower-power
  recurrences and the literal optimized terminating computable interpreter.
- Paper18 `f:cor:finite-coefficient`: full actual ordinal finite-coefficient
  identity for every k,n, including zero.
- Paper19 `lem:perturbed-control`: full control lemma over the stipulated
  primitive-recursive bounded simulation, including double-exponential growth.

- Paper20 `lem:local`: actual rational pole identities, unrestricted ordinary
  series coefficient rule and genuine regular rational expansion compatibility.

- Paper20 `lem:binary-transient`: every mixed word at the literal source
  threshold preserves properness and leaves only simple geometric poles.

- Paper20 `thm:residue-observer`: complete geometric residue-profile
  bijection, finite actual state/profile types, both literal maps/output and
  every source-prefix continuation with genuine presented-series indexing.

Each has an exact current-source comparator, native gate, source-matched
recursive evidence and independent final review. The acceptance records under
accepted/ are authoritative for scope. No whole main comparison theorem,
full-root build or CI pass is claimed.

## New supporting work

Paper16: persistent marking and named auxiliary typing laws; literal original-
spine application with the printed blocked-full/successful-staged example;
universal raw shift/substitution and bound-variable insertion identities.
Concrete typed finite substitution and successful full original-spine call
preservation are now checked (12 modules, seven exact supporting aliases).
Actual successful-call free-substitution covariance and finite simultaneous
composition are also checked (13 modules, eight exact supporting aliases).
Same-carrier locally nameless marking/covariance and concrete retained-binder
free-substitution typing are checked (11 modules, eight supporting aliases).
Thirteen independent named/DB signature, typing, validity, scoped-roundtrip
and fresh-opening foundation endpoints are checked (23 modules).
Actual Weak/Strict target ordinariness is checked (12 modules, two aliases).
All-environment Alpha-to-encoding preservation is checked (eight modules),
as is the genuine finite-environment/named opening bridge (nine modules).
Full independently generated Alpha characterization and named roundtrip
are checked (20 modules, two aliases). Comparison operation/clause
correspondence sufficient for the source-permitted DB elementary lemma
is independently reviewed, and the complete elementary lemma is checked.
Initial literal auxiliary/refinement tree endpoints are checked (29 modules,
six aliases), using a reviewed tagged representation under unchanged core caps.
Successful marking reflection is checked (28 modules, one exact alias).
Injective typed-name refinement renaming with actual witness/count preservation
is checked (28 modules, one exact supporting alias).
Actual fresh-opening synchronization preserving the refinement witness count
is checked (30 modules, one supporting alias).
Full refinement transitivity is checked (41 modules, one supporting alias),
using the actual right-witness constructor count and synchronized fresh openings.
Full two-environment substitution, arbitrary renaming and fresh opening
constituents are checked (45 modules, three aliases), with finite image
freshness and genuine depth-one composition. Actual full-call reflection
is checked (53 modules, one alias), and the complete eight-family source
syntax lemma has a fresh 55-module gate and independent final review.
Its literal-free raw call helpers
(22 modules, five aliases) and actual append/omission helpers (47 modules,
three aliases) are checked without asserting general call associativity.
All25-constructor/all7-judgment auxiliary-tree injective equivariance with
actual count preservation is checked (34 modules, one supporting alias).
Actual Abs/FAbs fresh-name synchronization with equal auxiliary-tree count
is checked (38 modules, two supporting aliases). Complete five-family
conservative elimination is checked (77 modules), after proof-only splitting
resolved the original memory-cap stops. Decision and height remain open. Actual owner
prefix omission/permutation/expansion/refined-copy prerequisites are checked
(50 modules, four supporting aliases). Complete unrestricted-target
refinement admissibility is checked (82 modules), including In/Marked1/
Marked2 reconstruction without ordinary-target contradiction or cut. Full
marking transport/removal/markability reflection is checked (34 modules).
Complete seven-family two-environment covariance is checked (60 modules).
Arbitrary bound-block algebra and typed empty-context closedness are checked
(56 modules), as is actual auxiliary splicing with explicit blocked-original
call escape (58 modules). The actual two-stage invariant is checked (60 modules),
and the complete prefix-escape endpoint has a fresh 69-module exact gate and
independent final review. Successful original full calls agree with unary
stages (63 modules, one-way only), and actual variable-spine source-success
inversion is checked (30 modules). Actual unary transport is checked through
all25 cases (116 modules); complete application covariance has a fresh
121-module gate and independent final review, without comparison cut.

Paper17: near-control modular/orbit, full numerical growth and joint primitive
recursion; factorial laws/orbit and a shared explicit finite-level bound.
Basic actual selected-control collapse estimates and the exact limit-part
predecessor recurrence, effective evaluation and high-head count arithmetic
are checked. Actual partial entry-search and affordable entry/orbit support
is checked (142 modules, two aliases). Full first-entry residues are checked
(150 modules). All displayed derived entry-field/bare-iterate/identity tables
are checked supporting results (151 modules), as is the literal CNF
relative-cost/arbitrary ordinary-addition absorption identity (60 modules).
Actual relative maximum/trajectory support (150 modules) and source
propagation (152 modules) are checked. Actual conditional count-lag support
is checked (164 modules), deriving survival rather than assuming it. Full
gap/input computed-tail and budget discharge is checked (171 modules).
Actual retained local phase, successor/positive-limit local tails and symmetric
quadratic coincidence are checked (170 modules, four supporting aliases).
Actual arbitrary lower-limit target admission/no-skip/shared-clock reset or
minimum-clock divergence is checked (165 modules, one supporting alias).
Full source-general thick-block separation and computed sufficient tail
are checked (180 modules). The full equal-gap certificate is checked (packet155); threshold certificates,
arithmetic decision and ground comparison remain separate unpaid obligations. The actual primitive-recursive
CNF profile and semantic finite joint-piece coverage are checked (73 modules),
and the actual total primitive-recursive highest-piece selector with complete
none/some/max-piece/source-sign correctness is checked (86 modules). Actual
Non-leading sensitive-unit oriented separation and arbitrary quadratic
admission are checked (188 modules), deriving actual visits, resets, budgets
and exceptions. The complete initial original-unit phase is checked (210 modules), including
actual synchronized first hits or oriented divergence and both exact quadratic
exceptions. Global lower-phase visitation and the full effective equal-gap
certificate are now checked through packets144 and155. Actual profile-band coupling to genuine shared
first-entry/norm clocks is checked (213 modules), retaining unequal upper
charge and different initial finite tails. Actual linear-tail k-first-hit/norm-clock/
terminal-relative-limit return, including k=0, is checked (186 modules).

Archive/migration is remotely verified. All80 archived-file hashes and local
compatibility paths pass, and all167 statement-source records reproduce from
current TeX. Existing mathematical sources, old proof files, counterexamples
and failed drafts remain preserved. Toolchain/cache restored at original pins.

Only entries under accepted/ designate accepted endpoints. Other candidate
files are drafts or pending final evidence/review even when a focused native
check has passed. A checksum or source file alone is not acceptance.

Acceptance records preserve each packet’s original scope and limitations. Later
packets may discharge a gap noted in an earlier record; the numbered register
and this status page describe current coverage. The read-only migration check
also enforces the exact register/acceptance bijection and evidence-file hashes.

Paper20: actual Basic-only rational Cartier decomposition and local pole rules,
unrestricted formal-series coefficient selection and canonical regular rational
presentation compatibility are checked. Original resource-stopped editions are
preserved; no legacy supplier or resource cap was changed. Both-selector
properness/denominator divisibility, actual geometric pole contraction, scalar
extension/mixed words, literal source multiplicity/clog budget and the complete
mixed transient are checked.

The actual finite source splitting field/all roots/Frobenius facts, exact F2
fixed field, full-root product interpolation and complete arbitrary-tuple
partial fractions are checked. States are independently defined by canonical
properness and denominator divisibility, not as a reconstruction range. Actual
canonical scalar extension and genuine algebraic-closure root multiplicity/
divisibility reflection prove the geometric-state equivalence; finite-field
root membership alone is not used. Unique F2 polynomial/rational descent,
all-root Frobenius transport and both independent-state coverage directions
are checked.

Both literal profile maps, actual rational/base-state commuting squares, the
literal output sum and genuine canonical series coefficient equality are
checked. Arbitrary regular F2 rational series satisfy both digit selectors at
every coefficient index; word induction proves the exact low-bit stride and
prefix concatenation law. Literal source P/A_d regularity, post-transient state
membership, unique initial profile and every continuation's original presented
coefficient are checked.

The actual geometric-state/profile Equiv with literal PF image equality and
finiteness of both types is checked. The complete printed residue-observer
theorem has a fresh fourteen-conjunct gate, 77-module recursive evidence and an
independent final review. This is not whole-paper completion. Separate prose
assertions about F2-linearity, exact squarefree cardinality/model and executable
field/root/matrix/PF conversion remain unclaimed, as do unrelated later
numbered results. No arbitrary Laurent-coefficient or full-root/CI claim is made.

Initial higher principal-parts coverage is checked as supporting packet103
(30 modules): full polynomial-part uniqueness, proper degree elimination and
actual initial source coverage. Repeated Cartier higher-pole vanishing,
simple-pole iteration, finite sums and initial principal reduction are checked
as supporting packet106 (20 modules). The complete scalar-profile corollary
is now checked by a fresh 56-module gate, genuine initial coefficient selection,
source threshold and output assembly (packet108). Its trace-grouping and
algorithmic prose are not credited by that numbered result.

Latest supporting work: bounded ordinary-final cut edge/matching and
weak-strict occurrence transports are checked; their actual right-witness
size-bounded induction hypotheses are explicit. The complete original
ordinary-final cut is now checked by a fresh177-module gate and independent
review, discharging both hypotheses internally (packet142).
The default-policy original-domain/source equality program is checked, as
are arbitrary-computable-policy literal shape and constant/application
constructor programs. Complete literal partial and abstraction calibration/programs are now checked;
full policy-parametric source assignment is checked (packet160), with genuine
original admissible-substitution equality frontend checked (packet166). Pure successor/limit, highest-piece geometry,
terminal phase and actual divergence-to-first-entry order are checked; the
complete effective equal-gap assembly is checked (packet155).

The actual-period theorem remains pending. Reviewed removal of genuinely
unused import branches allowed the generic Laurent and initial-residue proofs,
then their original four-endpoint union, to pass unchanged caps (packet143).
A separate full-period attempt stopped at the legacy tuple least-period proof;
the separated genuine tuple-existence proof also exceeded the original cap.
The period route is now PARKED with no further period native attempts. Every
failed edition is preserved, with no legacy or resource-limit edits.

The complete pure-phase effective comparison certificate is checked
(242 modules, packet144): literal sign/tail programs and actual first-hit
clocks/orbits are proved. Executable original-unit initial-pass classification is checked (packet150);
global equal-gap assembly is checked (packet155). Genuine merely-Computable ranked
recursion, literal policy partial and complete abstraction are checked
(packets140,146,153), and full policy-parametric source assignment is checked (packet160);
the original admissible-substitution equality frontend is checked (packet166).
Typed closing and close/open identity are checked supporting endpoints
(packets152,154); genuine capturing-context stability and complete original
context coverage are checked in the full four-way theorem (packet165).

Full paper17 threshold remains UNACCEPTED and its route is PARKED after
repeated unchanged RSS stops, including the materially reduced Guard root.
Valid numerical/Partrec/tail-bridge supports do not substitute for its full gate.

### Source finite definition and covariance (225)

Current17 `lem:source-finiteness` is checked after a fresh 207-module gate and independent final. Actual selected-control semantic grades, scalar calibration, successful literal programs and full tracked-free covariance are proved. Output bounds, weak-scalar and the parked threshold remain separate.

### Limit-exponent mass separation (226)

Current18 `u:thm:limitmass` is checked with fresh 185-module evidence and independent final. The exact threshold, independent masses, actual cut/count transport and effective lexicographic consequence are discharged. Later global ordering and decision claims remain separate.

### Standard residues and source universe (227–228)

Current19 `lem:standard-residues` is checked after a fresh 14-module gate and independent final, preserving the exact all-level and shifted-threshold clauses. Seven actual source-universe foundation endpoints are accepted separately as supporting only; full closure and decision remain pending.

### Successor cocycle and small kernels (230–231)

Current18 `u:lem:successor` and `u:lem:small` are checked by a fresh 112-module gate and independent final. Exact genuine domains, real retained-prefix cut/count, all-input evenness and exact ceiling mass classes are proved. Higher-degree mass ordering and global comparison remain separate.

### Higher-degree strict mass order (236)

Current18 `u:thm:mass` is checked after a fresh 215-module gate and independent final. Actual predecessor induction and genuine residual cuts establish strictness for every genuine mass pair under the exact printed executable thresholds. Complete principal word order and general comparison remain separate.

### Broad numerical kernel recursion (244)

Current18 `m:lem:kernel-recursion` is checked after fresh 185-module evidence and independent final. The actual numerical domain permits masses above the initial input and the zero-suffix boundary. New process/base proofs and a separately proved padded-domain bridge discharge the full source scope; numerical maximum/count programs are genuinely computable. No global comparison promotion follows.

### Selected-control weak scalar (245)

Current17 `lem:weak-scalar` is checked after fresh 203-module evidence and independent final. All three source clauses retain actual occurring-vector admissibility, literal partial success and grades, derived collapse guard and genuine naked-delta grades/freeness. Output norm bounds, box and parked threshold remain separate.

### Exact first-free subtree bound (247)

Current17 `lem:first-free-subtree` is checked after fresh 222-module evidence and independent final. Actual selected child norms and grade-budget path retain the original exact multiplier, with genuine all-one bounded-root calibration and already-free high roots. Delta output norm and box are still separate.

### Exact uniform separation (249)

Current18 `m:lem:uniform` is checked after fresh 185-module evidence and independent final. The full broad numerical domain, literal constants, signed depths, arbitrary separation parameter and effective equality tail are retained. Actual scheduled-count calibration and quantitative block proofs discharge the statement; arithmetic decision remains separate.

### Exact bounded delta norm (251)

Current17 `thm:delta-bounded-norm` is checked after fresh 233-module evidence and independent final. Actual partial budgets follow from first-free bounds, naked delta retains all original branches and occurring-vector support, and the original scalar multiplier norm identity is exact. Box and source-assignment results remain separate.

### Every-request observation closure (252)

Current16 `lem:observation-closure` is checked after fresh 102-module evidence and independent final. Seven request sorts and eighteen local edges cover failed and pending attempts independently of comparison success; both original weak/strict roots retain actual type, source and observation invariants. Finite-domain construction, fixedpoint adequacy and decision remain separate.

### Both source box clauses (254)

Current17 `lem:source-box` is checked after fresh 243-module evidence and independent final. Actual ambient and independently constructed tracked-head grades, level-zero tail and universal original F2 guard are retained. Canonical assignment, generated-source and threshold remain separate.

### Exact counter expansion and collision (255)

Current18 `m:lem:counter` is checked after fresh 254-module evidence and independent final. Actual numerical dynamic inputs are calibrated only after their affordability is derived. Full signed expansion, strict bands, collision/rank characterizations and effective common tails are retained. Residue and general comparison remain separate.

### Complete selected canonical domain (257)

Current17 `prop:canonical-domain` is checked after fresh 302-module evidence and independent final. Actual selected assignments retain all recursor/binder/internal types, generated-to-head grammar and true retained abstraction, with merely-effective code construction. Generated arithmetic image and comparison remain separate.

### Kernel residues and actual source addition (259–260)

Current18 `m:lem:kernel-residues` is checked with fresh 207-module evidence, preserving actual budget transfer, signed domains and genuine partition DP/residue programs. Current19 `lem:addition` is checked with fresh 241-module evidence, all-policy typed gadgets, actual source-growth discharge and a primitive-recursive shared DAG generator. Both received independent final review; general Boolean compiler/hardness remain separate.

### Actual selected generated source image (261)

Current17 `thm:generated-source` is checked after fresh 545-module evidence and independent final. Actual selected scalar circuits, closed positive coordinates, fixed-head shifts and effective literal source descriptions are retained for unrestricted internal syntax. No fixed-control semantic transfer or main comparison claim follows.

### Complete ordered maximum-variable guards (265)

Current18 `m:lem:guards` is checked after fresh 420-module evidence and independent final. Actual dynamic word calibration, well-founded finite compiler termination, accumulated domains and genuine quantitative gaps give exact three-way guards and same-variable decisions. Row cancellation and QE remain separate.

### Actual source sorting (266)

Current19 `lem:sort` is checked after fresh 246-module evidence and independent final. Actual all-policy S graphs share one valuation and source growth supplies the numeric pair coding. Composite eraser collision and Boolean compilation remain separate. The ten-contract finite-coordinate schema union267 is supporting only, not hereditary-lattice acceptance.

### Complete ranked row cancellation (269)

Current18 `m:lem:row` is checked after fresh 548-module evidence and independent final. Actual stack/rank termination, current-item sign bounds, numeric domains and shared-valuation family correlations are preserved. QE and decision remain separate. Composite eraser270 is generic-control/all-policy supporting work only.

Local three-party continuation (18 November, from 19:40 UTC; see
../local-two-sol-2026-11-18/WORKLOG.md). Paper19: derived detectors/aggregate/
wrappers (packet381, 156 modules) and checked renaming with exact finite table
acceptance (packet382, 147 modules) are checked supporting shared-DAG
operations; the full Plan compiler and `thm:compiler` remain pending. Paper16:
`lem:operator` is checked (packet383). Paper17: unverified drafts of the
unchanged-control seeded compiler, seeded system, single query and
`cor:standard-functional-hardness` comparator exist; none is accepted. Packets
381-383 were compiled on the local host, so their evidence paths are local;
reconcile_current_acceptance.py is host-bound and was not rerun over the 380
earlier remote-compiled packets.
Later the same evening: paper19 primitive gates, Plan compiler, comparison
outputs, continuation renaming, binary lowering, Boolean matrix and the
interleaved input compiler are checked supporting packets (384-387, 389-391),
paper16 interpreter environments is packet388, and paper19 `thm:compiler` is
checked (packet392). Paper17's five unchanged-control gates, including the
`cor:standard-functional-hardness` comparator, passed natively with
standard-only axioms and evidence; they await a review independent of their
author (root) and are not accepted.
Paper16 interpreter work (packets394-398): interpreter/helper monotonicity
and weakening naturality, scope agreement, free and bound substitution, and
fixed-point full application are checked supporting results. Packet396 also
contains a checked obstruction: at the bottom retained family the helper and
the interpretation of the successful marked call differ, so the literal
same-family reading of `lem:structural-interpretation`'s application clause is
false; the clause holds at fixed points (packet398). The numbered lemma stays
pending until the source states its intended family. Paper18's complete
whole-block projector is checked supporting packet393 after a fresh local
718-module gate.

### Exact actual residue-tuple period (699)

Current20 `thm:actual-period` is checked after a fresh local 79-module gate and independent final review
(21 November). The frozen three-conjunct target and its 14 pins are unchanged since the 18 November
pre-scope review. The parked resource stops were import footprint, not proof search: a new elementary
primitive-root lemma replaces the cyclotomic Mathlib instance and the proof modules now import their
suppliers privately; no target, definition, legacy module, checker or cap changed. Paper 20 stands at
**24 checked of 25**; `thm:main` remains pending and is not implied by this acceptance. The paragraph above
that calls the period route parked is historical.
[Record](accepted/699-actual-period.json) · [Final review](paper20/ACTUAL-PERIOD-FINAL-REVIEW.md) ·
[Resolution note](paper20/ACTUAL-PERIOD-RESOLUTION-2026-11-21.md)

### Exact inverse-threshold table (700)

Current17 `prop:threshold` is checked after a fresh local 290-module gate (21 November). The frozen
four-conjunct target `FullThreshold` and its six pins are unchanged since the 18 November pre-scope
review. The parked Guard stop was elaboration, not import footprint: `omega` was comparing actual
ordinal-norm terms as atoms. The norm guard now goes through a pure natural-number lemma, and three small
tactic repairs were needed in the never-before-compiled consumer proofs; no target, definition, checker
or cap changed. No independent final review was run, on the owner's stated instruction that compilation
with unchanged targets suffices; the record says so. Paper 17 stands at **27 checked of 33**; `thm:main`,
`thm:arithmetic`, `thm:ground` and the three arithmetic lemmas remain pending and are not implied by this
acceptance. Earlier paragraphs that call the threshold route parked are historical.
[Record](accepted/700-threshold.json) · [Resolution note](paper17/THRESHOLD-RESOLUTION-2026-11-21.md) ·
[Pre-scope review](paper17/THRESHOLD-PRE-SCOPE-REVIEW.md)

### Paper 20 main theorem (701)

Current20 `thm:main` is checked after a fresh local 324-module gate (21 November). Its target
`MainTheorem.Targets.CompleteMain` is new: the four printed items as the conjunction of the accepted
comparators of the statements the paper itself names as their proofs (`thm:transfer`; `lem:matrix`,
`thm:observer`, `lem:observable`; `lem:binary-transient`, `thm:residue-observer`; `lem:entry`,
`prop:omega-block`, equation (δ), `thm:actual-period`), plus the observability clause at the actual source
denominator and one new proved statement, `LinkedFirstBlock`, which places the first ω^ω block and its
parity inside the actual descent from ω^(ω+1)+(v−4). The target was frozen before proof and is unchanged.
**Its correspondence with the printed theorem has not been independently reviewed**; the argument is in the
source map. Paper 20 is now **25 checked of 25**.
[Record](accepted/701-main-theorem-paper20.json) · [Source map](paper20/MAIN-THEOREM-SOURCE-MAP.md) ·
[Freeze](paper20/MAIN-THEOREM-FREEZE.json)

### Finite inner normalization (702)

Current17 `lem:inner-termination` is checked after a fresh local three-module gate (21 November). Its
target `InnerTerminationTargets.FullInnerTermination` is new and self-contained: rows are finitely
supported integer coefficients on ordinary fields and on count fields (label, input rank); 𝓜 and 𝓥 are the
printed charge and occurrence count; one zero-class replacement removes a class with `2b + Σaᵢ = 0`, turns
ended prefixes into constants, merges the prefixes at the surviving input into one field and transfers each
higher prefix to at most two fields at that input. The theorem is the printed one: neither 𝓜 nor 𝓥
increases and 𝓜+𝓥 strictly decreases. Labels are abstract and nothing evaluates a field, so this is the
charge lemma only; exactness of the replacement for the actual counts is `lem:count-transfer`, still
pending. The target was frozen before proof and is unchanged. **Its correspondence with the printed lemma
has not been independently reviewed**, and it is Claude-authored rather than a Codex-owned comparator; the
argument is in the source map. Paper 17 stands at **28 checked of 33**.
[Record](accepted/702-inner-termination.json) · [Source map](paper17/INNER-TERMINATION-SOURCE-MAP.md) ·
[Freeze](paper17/INNER-TERMINATION-FREEZE.json)

### Exact cancellation and transfer (703)

Current17 `lem:count-transfer` is checked after a fresh local 266-module gate (21 November). Its target
`Targets.FullCountTransfer` is new and is stated on the actual descent, for both selected controls:
equation (count-core) for every long proper interval, with the identity prefix as the case λ = μ + ω²; the
exact zero-class replacement for any finite class with `2b + Σaᵢ = 0`; merging of equal-input prefixes with
equal entry norms; the gap order forced by equal entry norms at distinct inputs; and the rank transfer
`τ_{Q'}(x) = τ_H(x) + τ_{P'}(y)` with `y = E_H(x)` on the effective inverse-table tail. The exact count
formula was previously available only inside the long-entry residue proof; it is now a statement. Suppliers
are the accepted entry orbit, affordable cocycle, gap-input comparison, inverse table and certificate
range. The target was frozen before proof and is unchanged. **Its correspondence with the printed lemma has
not been independently reviewed**, and it is Claude-authored; the argument is in the source map. The
iteration of transfers over a class is not restated, and record 702's abstract replacement is not formally
linked to these identities. Paper 17 stands at **29 checked of 33**; `thm:arithmetic`, `lem:field-comparison`,
`thm:ground` and `thm:main` remain pending.
[Record](accepted/703-count-transfer.json) · [Source map](paper17/COUNT-TRANSFER-SOURCE-MAP.md) ·
[Freeze](paper17/COUNT-TRANSFER-FREEZE.json)

### Comparison preserving input order (704)

Current17 `lem:field-comparison` is checked after a fresh local 278-module gate (21 November). Its target
`FieldComparison.FullFieldComparison` is new. Fields are `iterate a` (f^a(u)) and `entry a λ μ`
(f^a(E_{λ,μ}(u))) on normal-form notations, with actual first-entry values. Two explicit computable
normalizers give the form of a comparison: on the branch x < y either a fixed answer or one accepted
inverse-table row comparing y with a proper parameter field read at x; on the identified branch always a
fixed answer. Both are proved correct for both selected controls beyond a tail depending only on the two
fields, by cancelling common iterates, peeling the remainder off the opposite entry through the endpoint
μ + ω·c (a new exact statement, from the cocycle and the short-entry count), and then applying gap-input,
the inverse table or the equal-gap certificate. Limits, all recorded: entry fields must carry long
intervals (short entries are bare iterates by a separate clause, but the classification is not a program);
the tail is existential; the normalizer has no `Primrec` theorem on raw codes. The target was frozen
before proof and is unchanged. **Its correspondence with the printed lemma has not been independently
reviewed**, it is Claude-authored, and it contains more modelling choices than 702 and 703. Paper 17
stands at **30 checked of 33**; `thm:arithmetic`, `thm:ground` and `thm:main` remain pending.
[Record](accepted/704-field-comparison.json) · [Source map](paper17/FIELD-COMPARISON-SOURCE-MAP.md) ·
[Freeze](paper17/FIELD-COMPARISON-FREEZE.json)
