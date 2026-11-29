module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2
public import LogicLineages.PersistentMarking.NumberedWindowInternalDownwardTargets

/-! Frozen targets: downward closure of computability on carriers (map row N7 of
`verification/local-fable-trio-2026-11-27/fableB3/TYPED-COMPUTABILITY-MAP.md`; Fable C,
28 November 2026).

Printed (`ordinals.tex`, proof of `lem:arithmetic-accessibility`): "computability is preserved
by ⇝ and R_S … Function-side closure gives downward closure of (T)."

Fable B3's finding (map row N7): the frozen
`NumberedWindowInternalDownwardTargets.ApplicationEdgeMatching` has no carrier premise on the
source of the edge and is not derivable on the installed window. `CarrierMatching` is that
statement with the premise `carrier f` added; `CarrierDownward` is the downward closure with the
same premise. `CarrierDownwardFromMatching` is the type induction of
`NumberedWindowInternalDownwardChecks.exact_ComputabilityDownward` redone with the carrier
premise: the recursion stays inside carriers because the result of an accepted application is a
carrier (`applicationOutput` of the joined rules).

Not claimed: `CarrierMatching` (named, not asserted), `ApplicationEdgeMatching`. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCarrierDownwardTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAccessibilityRules (edge)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowComputabilityFormulaTargets (accepts formula)
open NumberedWindowInternalDownwardTargets (matched)
open NumberedWindowInternalNeutralFactsTargets (D)
open NumberedWindowInternalProbeTargets (typedAt)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)
open Paper16AccessibilityMilestoneTypedRowsTargetsV2
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (carrierOn)

variable {S : Spine.Signature} {K : List Ty} {W : List ProbeTy}

/-- Round-6 M1 with the carrier premise: an accepted application of the target of a positive
path out of a carrier `f` is matched by an accepted application of `f` whose result reaches
it. Named, not asserted. -/
def CarrierMatching (A : InstalledWindow S K W) (c : Nat) : Prop :=
  ∀ (α : Type) (Γ : List (Formula α)) (f g u v : OTerm α),
    D A.presentation c Γ (carrierOn A c f) →
    D A.presentation c Γ (edge A.presentation false c f g) →
    D A.presentation c Γ (accepts (windowApp A) g u v) →
    D A.presentation c Γ (matched A.presentation (windowApp A) c f u v)

/-- Downward closure of computability along positive paths out of carriers, at every type. -/
def CarrierDownward (A : InstalledWindow S K W) (c : Nat) : Prop :=
  ∀ (τ : LogicLineages.OrdinalComparison.Source.Ty) (α : Type) (Γ : List (Formula α))
    (f g : OTerm α),
    D A.presentation c Γ (carrierOn A c f) →
    D A.presentation c Γ (formula (windowApp A) τ f) →
    D A.presentation c Γ (edge A.presentation false c f g) →
    D A.presentation c Γ (formula (windowApp A) τ g)

/-- N7 on carriers from the carrier-relativized matching. -/
def CarrierDownwardFromMatching : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (L₀ : Program 3) (U : Program 2) (c : Nat),
    JoinedAt A L₀ U c → CarrierMatching A c → CarrierDownward A c

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCarrierDownwardTargetsV2
