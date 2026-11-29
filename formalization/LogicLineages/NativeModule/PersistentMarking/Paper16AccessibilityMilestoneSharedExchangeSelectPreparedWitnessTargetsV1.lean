module

public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawRunRootTargets
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSyntaxProof

/-! Syntactic arithmetic substitution in the original sparse root witness. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectPreparedWitnessTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)

def SelectPreparedWitnessCongruence : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (p q : OTerm α),
    Nonempty (Derivation B Γ (eqn p q)) →
    Nonempty (Derivation B Γ (eqn (rootWitnessTerm p) (rootWitnessTerm q)))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectPreparedWitnessTargetsV1
