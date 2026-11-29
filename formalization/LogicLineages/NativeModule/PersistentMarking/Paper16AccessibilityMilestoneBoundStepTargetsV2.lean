module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBoundNeutralTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneHeadRawStepTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneTypeFrontWindowTargetsV2
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralHeaderLeastGuardProof

/-! Frozen targets: N4, second half — the only direct reduct of a bound variable is a bottom
(`lem:arithmetic-accessibility`; map row N4 `BoundStep`; field 13 `boundStep` of
`SubstitutionRows` at `P.bound := boundSource = atomSource 1 2`, request 1 of the section
"Assigned to the programs lane" of
`verification/local-fable-trio-2026-11-27/fableC/REMAINING-PREMISES.md`; Fable D2,
28 November 2026).

* `BoundStep A c` — field `boundStep` of `SubstitutionRows A L₀ U c P` word for word, with
  `P.bound` replaced by `boundSource`.
* `BoundStepOnHeadWindow` — `BoundStep A c` for every installed window whose raw program is the
  joined raw checker at the fronted witnesses `headFrontLeaf leaves`, `headOther other`, whose
  least program is `guardedLeast (headerLeast L₁)`, and whose window leaf has the stored-type law
  at bottom keys. All three hypotheses are exported by `exact_HeadLiteralWindowRows`
  (`A.raw = …`, `A.least = memoFilteredLeast …`, `StoredTypeLeaf 3 1 base`).

Not claimed: anything about other source shapes; field 12 (`exact_BoundNeutral`, gated by
Fable D); `N4` computability of bound variables (Fable C: `exact_BoundVariablesComputable`). -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBoundStepTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open LogicLineages.OrdinalComparison.Source
open ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalNeutralFactsTargets (D atom direct)
open NumberedWindowInternalAtomicRefinement (bottomSource)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalLiteralAtomicLeastGuardProof (guardedLeast)
open NumberedWindowInternalLiteralHeaderLeastGuardProof (headerLeast)
open NumberedWindowInternalLiteralJoinedRawFunctionLiftProof (selectedJoinedRaw)
open NumberedWindowInternalLiteralBetaLeafProof (withBetaLeaf)
open NumberedWindowInternalLiteralLambdaFrameProof (lambdaFallback)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)
open Paper16AccessibilityMilestoneTypedRowsTargetsV2 (windowHop)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (carrierOn)
open Paper16AccessibilityMilestoneBoundNeutralTargetsV2 (boundSource)
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headFrontLeaf headOther)
open Paper16AccessibilityMilestoneTypeFrontWindowTargetsV2 (StoredTypeLeaf)

variable {S : Spine.Signature} {K : List Ty} {W : List ProbeTy}

/-- Field `boundStep` of `SubstitutionRows` at the bound-variable recognizer `boundSource`. -/
def BoundStep (A : InstalledWindow S K W) (c : Nat) : Prop :=
  ∀ (α : Type) (Γ : List (Formula α)) (x y : OTerm α),
    D A.presentation c Γ (carrierOn A c x) →
    D A.presentation c Γ (atom boundSource x) →
    D A.presentation c Γ (direct A.presentation (windowHop A) c x y) →
    D A.presentation c Γ (atom bottomSource y)

/-- `BoundStep` from the installed raw and least codes and the stored-type law of the window
leaf at bottom keys. -/
def BoundStepOnHeadWindow : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (s : Settings) (base : Program 2) (Tg V baseM Vb : Program 1) (U : Program 2)
    (leaves : Nat → Program 3) (other L₁ : Program 3),
    A.raw = selectedJoinedRaw s base Tg V A.typeGuard baseM
      (withBetaLeaf Vb U (headFrontLeaf leaves)) (lambdaFallback (headOther other)) →
    A.least = guardedLeast (headerLeast L₁) →
    StoredTypeLeaf 3 1 base →
    ∀ c : Nat, BoundStep A c

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBoundStepTargetsV2
