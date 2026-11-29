module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierDownwardTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneGeneralSeedLeastTargetsV2

/-! Frozen targets: backward application matching on carriers from the joined rules and K2
(map row N7 of `verification/local-fable-trio-2026-11-27/fableB3/TYPED-COMPUTABILITY-MAP.md`;
Fable C2, 28 November 2026; source map
`verification/local-fable-trio-2026-11-27/fableC2/N7-MATCHING-SOURCE-MAP.md`).

Printed (`ordinals.tex`, proof of `lem:arithmetic-accessibility`): "computability is preserved
by ⇝ and R_S … Function-side closure gives downward closure of (T)."

`CarrierMatching A c` (frozen in `Paper16AccessibilityMilestoneCarrierDownwardTargetsV2`):
`carrier f`, `edge f g`, `accepts g u v ⊢ ∃w (accepts f u w ∧ edge w v)`.

`CarrierMatchingFromSeedLeast`: it holds on every installed window with the joined rules
(`JoinedAt`, used for `forward` only) and K2 for arbitrary carriers (`GeneralSeedLeast`). Both
are exported by the reference window (`ShapeLiteralWindowRows`).

`CarrierDownwardFromSeedLeast`: hence downward closure of computability along positive paths
out of carriers (N7 on carriers) on such a window.

Not claimed: `ApplicationEdgeMatching` (no carrier premise), any other row. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCarrierMatchingTargetsV2

open LogicLineages.OrdinalComparison.TerminationOrdering
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)
open Paper16AccessibilityMilestoneTypedRowsTargetsV2 (JoinedAt)
open Paper16AccessibilityMilestoneGeneralSeedLeastTargetsV2 (GeneralSeedLeast)
open Paper16AccessibilityMilestoneCarrierDownwardTargetsV2 (CarrierMatching CarrierDownward)

/-- Round-6 M1 with the carrier premise, from the joined rules and K2 for arbitrary carriers. -/
def CarrierMatchingFromSeedLeast : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (L₀ : Program 3) (U : Program 2) (c : Nat),
    JoinedAt A L₀ U c → GeneralSeedLeast A c → CarrierMatching A c

/-- N7 on carriers from the joined rules and K2 for arbitrary carriers. -/
def CarrierDownwardFromSeedLeast : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (L₀ : Program 3) (U : Program 2) (c : Nat),
    JoinedAt A L₀ U c → GeneralSeedLeast A c → CarrierDownward A c

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCarrierMatchingTargetsV2
