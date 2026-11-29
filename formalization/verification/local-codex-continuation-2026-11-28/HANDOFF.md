# Papers continuation, 28 November 2026

The current public worktree is `logic-lineages-papers-formalization-2026-11-25`, branch
`formalization/paper16-continuation-2026-11-25`. Fetch completed; local HEAD and upstream both
remain `dca7fbc8c`. Preserve the substantial owner work after that commit, including the head
window and its open-rows assembly. This continuation is local and uncommitted. No compiler or
provider job remains running. [Release](RELEASE.md)

## Checked progress

The explicit program `Paper16AccessibilityMilestoneRawDepthTargetsV3.rawDepth` reads the third
field of the original address (`rawLeast`) and compares it with the supplied natural bound.
`Paper16AccessibilityMilestoneRawDepthProofV3` proves:

- `exact_RawDepthZero`: no address is accepted at bound zero.
- `exact_RawDepthTotal`: every input has a successor bound, obtained inside the arithmetic
  derivation, without a carrier premise.
- `exact_RawStackDepthRows`: at every installed window, any stack-program tuple with
  `P.depth = rawDepth` has the exact `depthZero` and `depthTotal` fields of the frozen `OpenRows`.

The native ThinkPad gate passed in receipt `1795852576304694477-2343314` (3,769 rows; the new proof
compiled, 2.01 CPU seconds, peak RSS 1,257.5 MiB). All three axiom audits list only `propext`,
`Classical.choice`, `Quot.sound`. The two fields match `OpenRows` modulo comments and whitespace.
[Source map](RAW-DEPTH-SOURCE-MAP.md) · [Evidence](RAW-DEPTH-EVIDENCE.json)

V2's failed target is preserved; V3 fixes its missing namespace opening without changing any
program or proposition. Failed V3 proof editions are in `drafts/`; their gate logs record the
namespace, tuple-renaming and inference errors. No failed edition is counted as checked.

## Current accessibility boundary

The latest previous selection is `exact_HeadLiteralWindowOpenRows`, receipt
`1795851917851129043-2335490` (not the earlier shape-window selection in the old summary).
It already supplies `BoundStep` and `LambdaStep` on the same window, plus matching, downward
closure and the conditional open-rows-to-all-terms assembly. The saved gate-9 log proves this
even though the previous lane ledger stopped after gate 8.

Four of the original 30 `OpenRows` fields now have suppliers: those two step laws on the head
window, and the two new depth laws when `P.depth = rawDepth`. The other 26 fields, including
`boundRecognizer : P.bound = boundSource`, remain conditions on a completed program selection.
This count does not assert existence of all the programs or those 26 derivations.

Next: prove the recursive child bounds for this concrete depth program. The application,
lambda and constructor branches must keep the actual least representatives and show that
their raw coordinates decrease. Reading the third address field, rather than bounding the
whole address, avoids an artificial dependence on the growing encoded context. The current
proof supplies no recursive decrease law. Simultaneous substitution, the beta-target program,
constructor coordinate programs and their remaining rows are still required. The earlier
full list is `local-fable-trio-2026-11-27/fableC2/REMAINING-PREMISES.md`, qualified by this update.

The numbered register remains **161 checked / 6 pending**. Full arithmetic accessibility and
the resulting upper/height/main statements remain pending. No manuscript wording decision or
numbered promotion was made.

## Why the count was previously 162

The owner's recollection is correct. This is an adoption history, not a missing-branch count:

| Date | Commit | Checked / pending | Change |
| --- | --- | --- | --- |
| 22 November | `8b2613c8c` | 162 / 5 | Native iteration and realization adopted; structural interpretation already checked. |
| 24 November | `45e68be93` | 160 / 7 | Reconciliation returned structural interpretation and realization to pending for exact manuscript correspondence. Their Lean proofs and historical acceptance records were preserved. |
| 25 November | `3bcf03eb2` | 161 / 6 | Structural interpretation re-adopted on the expanded source-matched target. |

All three commits, and the later 162/5 checkpoint `a4df2fc99`, are ancestors of current HEAD.
A direct comparison of the 167 row statuses from the 162 checkpoint to HEAD finds exactly one
difference: `16-persistent-marking-termination-ordering:lem:realization` remains pending.
The [reconciliation review](../reconciliation-2026-11-24/REVIEW.md) explicitly documents both holds.
The structural re-adoption is
`paper16-remaining-targets-2026-11-25/STRUCTURAL-SCOPE-ACCEPTANCE.json`.

The realization proof establishes transport from strict predecessor to original, whereas the
printed sentence claims transport from original to strict predecessor. The latter now has a
checked counterexample (`Paper16RealizationDirectionProof.exact_NotPrintedRealization`). The
November 27 [wording proposal](../local-fable-trio-2026-11-27/root/P16-REALIZATION-WORDING-PROPOSAL.md)
reverses that sentence to agree with the saved proof; it has not been applied. This is why
that row cannot currently count toward 162. No proof source was lost or deleted by this hold.

On 28 November the `CURRENT-COMPARISON-TARGETS.json` summary field was also found still saying
160/7 although its actual rows already said 161/6. Only that stale summary was corrected;
no row status or acceptance changed. Future count reports should count the rows and explain
this history, rather than silently repeating 161 as if 162 had never been reached.

## Compiler resources

Both active wrappers (`local-fable-trio-2026-11-27/gate.sh mathlib` and
`remote-thinkpad/tp.sh gate`) now use 4096 MiB heap and process-tree RSS caps, retaining the
2048 MiB free-memory floor, one thread, existing CPU/wall limits and machine-wide locks. The
ThinkPad was on mains with about 19 GiB available. Its 6 GiB systemd scope is sufficient and
unchanged. The local wrapper forwards the caps to the mirrored checker; no separate remote
wrapper is used. The successful new native proof receipt records both 4096 MiB caps.

Cache reuse now permits evidence from smaller heap/RSS limits, retaining all other profile
settings exactly. Source, compiler, imported-object, receipt and proof-log checks remain in
place. Every reused row records its original `verified_profile`; stricter limits force a
new check. The head-window gate at the new limits reused all 4,070 rows in receipt
`1795852227513891930-2339243`, avoiding a cold rebuild.

Validation: shell syntax and scoped `git diff --check` passed; 41 cache/resource-monitor
tests passed, including five new regressions for increasing/decreasing caps and evidence
integrity. A full 55-test run had 50 passes and five fixture errors because this sparse
checkout lacks the CI workflow and calculator helper referenced by those tests. Neither
fixture nor CI was changed. [Resource evidence](RESOURCE-EVIDENCE.json)
