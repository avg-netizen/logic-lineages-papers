module

public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipTargets
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListCodecSupportProof

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextScratchMemberCasesTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open NumberedWindowInternalSparsePathEnvelopeTargets (z)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)

def OpenScratchMemberCases : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)),
    (∀ (scratch key : OTerm α),
      Nonempty (Derivation B Γ (eqn scratch z)) →
      Nonempty (Derivation B Γ (memberGraph scratch key)) →
      Nonempty (Derivation B Γ (⊥ : Formula α))) ∧
    (∀ (scratch head tail key : OTerm α) (goal : Formula α),
      Nonempty (Derivation B Γ (consGraph scratch head tail)) →
      Nonempty (Derivation B Γ (memberGraph scratch key)) →
      Nonempty (Derivation B Γ ((eqn head key).imp goal)) →
      Nonempty (Derivation B Γ ((memberGraph tail key).imp goal)) →
      Nonempty (Derivation B Γ goal))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextScratchMemberCasesTargetsV1
