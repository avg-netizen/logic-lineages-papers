module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeParsedEmitterObjectTargets
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSyntaxProof

/-! A positive argument address emitted by the actual finite typed mapper
carries an actual successful least run at the original seed. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesChildTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (childAddress)

def ConstructorChildAddressCases : Prop :=
  ∀ (L : Program 3) (types : List Nat) (B : Positive (Fin 1))
    (α : Type) (Γ : List (Formula α)) (ctx seed a : OTerm α) (goal : Formula α),
    Nonempty (Derivation B Γ (programGraph (childAddress L types) (suc a) ![ctx,seed])) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (ty : Nat) (k : OTerm β),
      ty ∈ types →
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      Nonempty (Derivation B Δ (programGraph L (suc k) ![ctx.relabel j,numeral ty,seed.relabel j])) →
      Nonempty (Derivation B Δ (eqn (suc (a.relabel j)) (addressTerm (ctx.relabel j) (numeral ty) k))) →
      Nonempty (Derivation B Δ (goal.relabel j))) →
    Nonempty (Derivation B Γ goal)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesChildTargetsV1
