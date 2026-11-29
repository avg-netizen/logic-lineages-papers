module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBoundCoordinatesTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeParsedEmitterObjectTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseCanonicalAddressThinDefinitions

/-! Physical coordinates and the original window of an arbitrary scalar address. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackScalarFrameTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalSparseAddressPositiveOpenTargets (addressReport)
open NumberedWindowInternalSparseCanonicalAddressThinDefinitions (addressScalar)
open NumberedWindowInternalLiteralFiniteScalarGuardProof (finiteScalar)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)

def FiniteScalarFrameCases : Prop :=
  ∀ (cv tv : Program 1) (Q L : Program 3) (codes : List Nat)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (q : OTerm α) (goal : Formula α),
    let i := finiteScalar (addressScalar cv tv Q L) codes
    G B Γ i (suc z) ![q] →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (ctx ty raw : OTerm β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) →
      Nonempty (Derivation B Δ (eqn (q.relabel j) (addressTerm ctx ty raw))) →
      Nonempty (Derivation B Δ (addressReport (q.relabel j) ctx ty raw)) →
      G B Δ cv (suc z) ![ctx] →
      G B Δ tv (suc z) ![ty] →
      Nonempty (Derivation B Δ (windowAt Q ctx ty raw)) →
      G B Δ L (suc raw) ![ctx,ty,raw] →
      Nonempty (Derivation B Δ (goal.relabel j))) →
    Nonempty (Derivation B Γ goal)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackScalarFrameTargetsV1
