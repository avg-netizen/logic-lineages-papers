module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramFreshAssemblyTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramSearchedBridgeTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramSearchedOutcomeTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramSearchedTypingTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierDownwardTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneLambdaInvariantTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneLambdaStepTargetsV2

/-! The original lambda invariant on the installed searched beta program. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedLambdaReductsTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalAccessibilityRules (edge)
open ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH)
open NumberedWindowInternalLiteralNeutralAtomProof (neutralSource)
open NumberedWindowInternalAtomicRefinement (freeSource)
open NumberedWindowInternalNeutralFactsTargets (D atom direct)
open NumberedWindowInternalProbeTargets (typedAt)
open NumberedWindowInternalSparseApplicationFrontend (applicationGuard)
open NumberedWindowScalarAlgorithm (Settings)
open Paper16AccessibilityMilestoneBetaTargetProgramFreshAssemblyTargetsV2 (SearchedVariableTarget)
open Paper16AccessibilityMilestoneBetaTargetProgramSearchedBridgeTargetsV1 (SearchedOutcomeTarget)
open Paper16AccessibilityMilestoneBetaTargetProgramSearchedOutcomeTargetsV1 (SearchedTargetOutcome)
open Paper16AccessibilityMilestoneBetaTargetProgramSearchedTypingTargetsV1 (searchedBeta SearchedTargetTyped)
open Paper16AccessibilityMilestoneCarrierDownwardTargetsV2 (CarrierDownward)
open Paper16AccessibilityMilestoneLambdaInvariantTargetsV2 (betaTarget)
open Paper16AccessibilityMilestoneLambdaStepTargetsV2 (LambdaStep)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (carrierOn)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)
open Paper16AccessibilityMilestoneTypedRowsTargetsV2 (JoinedAt LambdaReducts windowHop)

variable {S : Spine.Signature} {K : List Ty} {W : List ProbeTy}

structure SearchedB8Rows (A : InstalledWindow S K W) (C : Program 3) (s : Settings)
    (U : Program 2) (c : Nat) : Prop where
  /-- B8 at a variable: a function-side step moves the beta target at a free variable along
  a genuine positive path (no step is lost under a variable). -/
  variableInstanceStep : ∀ (σ τ : LogicLineages.OrdinalComparison.Source.Ty) (α : Type)
      (Γ : List (Formula α)) (x y u w : OTerm α) (goal : Formula α),
    D A.presentation c Γ (carrierOn A c x) →
    D A.presentation c Γ (typedAt (chosenH A.probes W) (.arrow σ τ) x) →
    D A.presentation c Γ (atom neutralSource x).not →
    D A.presentation c Γ (direct A.presentation (windowHop A) c x y) →
    D A.presentation c Γ (atom neutralSource y).not →
    D A.presentation c Γ (carrierOn A c u) →
    D A.presentation c Γ (atom freeSource u) →
    D A.presentation c Γ (betaTarget (searchedBeta A C s U) x u w) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (w' : OTerm β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) →
      D A.presentation c Δ (betaTarget (searchedBeta A C s U) (y.relabel j) (u.relabel j) w') →
      D A.presentation c Δ (edge A.presentation false c (w.relabel j) w') →
      D A.presentation c Δ (goal.relabel j)) →
    D A.presentation c Γ goal
  /-- B8 (round-6 M6): every beta target of a non-neutral direct reduct `y` of `x` is equal to,
  or a positive-path descendant of, the beta target of `x` at the same argument. -/
  instanceStep : ∀ (σ τ : LogicLineages.OrdinalComparison.Source.Ty) (α : Type)
      (Γ : List (Formula α)) (x y u w' : OTerm α) (goal : Formula α),
    D A.presentation c Γ (carrierOn A c x) →
    D A.presentation c Γ (typedAt (chosenH A.probes W) (.arrow σ τ) x) →
    D A.presentation c Γ (atom neutralSource x).not →
    D A.presentation c Γ (direct A.presentation (windowHop A) c x y) →
    D A.presentation c Γ (atom neutralSource y).not →
    D A.presentation c Γ (betaTarget (searchedBeta A C s U) y u w') →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (w : OTerm β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) →
      D A.presentation c Δ (betaTarget (searchedBeta A C s U) (x.relabel j) (u.relabel j) w) →
      D A.presentation c Δ
        (eqn (w'.relabel j) w ⊔ edge A.presentation false c w (w'.relabel j)) →
      D A.presentation c Δ (goal.relabel j)) →
    D A.presentation c Γ goal

def LambdaReductsFromSearchedRows : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (L₀ C : Program 3) (s : Settings) (U : Program 2) (c : Nat),
    A.probes.applicationGuard = applicationGuard A.scalar A.least →
    JoinedAt A L₀ U c → CarrierDownward A c →
    SearchedOutcomeTarget A L₀ C s U c → SearchedTargetOutcome A L₀ C s U c →
    SearchedTargetTyped A C s U c → SearchedVariableTarget A C s U c → LambdaStep A c →
    SearchedB8Rows A C s U c →
    LambdaReducts A L₀ U c

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedLambdaReductsTargetsV1
