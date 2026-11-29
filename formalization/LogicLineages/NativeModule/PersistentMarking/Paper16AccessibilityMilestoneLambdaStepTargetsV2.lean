module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneLambdaInvariantTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBoundStepTargetsV2

/-! Frozen targets: B6, class part — a direct reduct of a typed non-neutral carrier is a bottom,
or again typed at the same arrow type and non-neutral (`lem:arithmetic-accessibility`; map row B6
`LambdaStepInversion`; row 16e `lambdaStep` of `LambdaInvariantRows`, request 2 of the section
"Assigned to the programs lane" of
`verification/local-fable-trio-2026-11-27/fableC/REMAINING-PREMISES.md`; Fable D2,
28 November 2026).

* `LambdaStep A c` — field `lambdaStep` of `LambdaInvariantRows A L₀ U c bt` word for word (it
  mentions neither `L₀`, `U` nor `bt`).
* `LambdaStepOnHeadWindow` — `LambdaStep A c` for every installed window with the fronted raw
  code, the least code `guardedLeast (headerLeast L₁)`, the stored-type law of the window leaf at
  bottom keys, and the finite typing split `CarrierTypingCases A c`. All four are exported by
  `exact_HeadLiteralWindowRows`.

Not claimed: the body step under the binder (rows 16f, 16g); any other row of
`LambdaInvariantRows`; `LambdaReducts`. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneLambdaStepTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open LogicLineages.OrdinalComparison.Source
open ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalNeutralFactsTargets (D atom direct)
open NumberedWindowInternalLiteralNeutralAtomProof (neutralSource)
open NumberedWindowInternalAtomicRefinement (bottomSource)
open NumberedWindowInternalProbeTargets (typedAt)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH)
open NumberedWindowInternalLiteralAtomicLeastGuardProof (guardedLeast)
open NumberedWindowInternalLiteralHeaderLeastGuardProof (headerLeast)
open NumberedWindowInternalLiteralJoinedRawFunctionLiftProof (selectedJoinedRaw)
open NumberedWindowInternalLiteralBetaLeafProof (withBetaLeaf)
open NumberedWindowInternalLiteralLambdaFrameProof (lambdaFallback)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow CarrierTypingCases)
open Paper16AccessibilityMilestoneTypedRowsTargetsV2 (windowHop)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (carrierOn)
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headFrontLeaf headOther)
open Paper16AccessibilityMilestoneTypeFrontWindowTargetsV2 (StoredTypeLeaf)

variable {S : Spine.Signature} {K : List Ty} {W : List ProbeTy}

/-- Field `lambdaStep` of `LambdaInvariantRows`. -/
def LambdaStep (A : InstalledWindow S K W) (c : Nat) : Prop :=
  ∀ (σ τ : LogicLineages.OrdinalComparison.Source.Ty) (α : Type)
      (Γ : List (Formula α)) (x y : OTerm α) (goal : Formula α),
    D A.presentation c Γ (carrierOn A c x) →
    D A.presentation c Γ (typedAt (chosenH A.probes W) (.arrow σ τ) x) →
    D A.presentation c Γ (atom neutralSource x).not →
    D A.presentation c Γ (direct A.presentation (windowHop A) c x y) →
    D A.presentation c (atom bottomSource y :: Γ) goal →
    D A.presentation c
      ((atom neutralSource y).not :: typedAt (chosenH A.probes W) (.arrow σ τ) y :: Γ) goal →
    D A.presentation c Γ goal

/-- `LambdaStep` from the installed raw and least codes, the stored-type law of the window leaf
at bottom keys and the finite typing split. -/
def LambdaStepOnHeadWindow : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (s : Settings) (base : Program 2) (Tg V baseM Vb : Program 1) (U : Program 2)
    (leaves : Nat → Program 3) (other L₁ : Program 3),
    A.raw = selectedJoinedRaw s base Tg V A.typeGuard baseM
      (withBetaLeaf Vb U (headFrontLeaf leaves)) (lambdaFallback (headOther other)) →
    A.least = guardedLeast (headerLeast L₁) →
    StoredTypeLeaf 3 1 base →
    ∀ c : Nat, CarrierTypingCases A c → LambdaStep A c

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneLambdaStepTargetsV2
