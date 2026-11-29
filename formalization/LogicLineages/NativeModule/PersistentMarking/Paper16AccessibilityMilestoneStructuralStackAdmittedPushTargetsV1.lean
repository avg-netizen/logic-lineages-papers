module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2

/-! Exact transport of the original pushed-bound row to an admitted stack. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedPushTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalNeutralFactsTargets (D atom)
open NumberedWindowOriginalComputabilityFormulaTargets (formulaType)
open Paper16AccessibilityMilestoneStructuralStackAdmittedTargetsV1 (admittedStack)
open Paper16AccessibilityMilestoneStructuralStackValidatedPushTargetsV1 (validatedStack)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2
  (StackPrograms pushed instantiated typedOn carrierOn)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)

variable {S : Spine.Signature} {K : List Ty} {W : List ProbeTy}

def BoundPushRow (A : InstalledWindow S K W) (c : Nat) (P : StackPrograms) : Prop :=
  ∀ (σ ρ : Ty), σ ∈ K → ρ ∈ K →
    ∀ (α : Type) (Γ : List (Formula α)) (u e stack b w : OTerm α) (goal : Formula α),
    D A.presentation c Γ (pushed P (formulaType σ) u e stack) →
    D A.presentation c Γ (carrierOn A c b) →
    D A.presentation c Γ (atom P.bound b) →
    D A.presentation c Γ (typedOn A ρ b) →
    D A.presentation c Γ (instantiated P stack b w) →
    (ρ = σ → D A.presentation c (eqn w u :: Γ) goal) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (b' : OTerm β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) →
      D A.presentation c Δ (carrierOn A c b') →
      D A.presentation c Δ (atom P.bound b') →
      D A.presentation c Δ (typedOn A ρ b') →
      D A.presentation c Δ (instantiated P (e.relabel j) b' (w.relabel j)) →
      D A.presentation c Δ (goal.relabel j)) →
    D A.presentation c Γ goal

def AdmittedPushBoundTransfer : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (c : Nat) (seed : Program 2) (head : Program 1) (argument : Program 2),
    BoundPushRow A c (validatedStack A.scalar A.contextGuard A.least seed head argument) →
    BoundPushRow A c (admittedStack A.scalar A.contextGuard A.least seed head argument)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedPushTargetsV1

