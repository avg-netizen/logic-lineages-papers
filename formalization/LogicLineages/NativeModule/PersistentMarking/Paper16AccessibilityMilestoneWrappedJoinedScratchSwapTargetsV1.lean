module

public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralCountDefinitions
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListCodecSupportProof

/-! An adjacent head swap preserves the original positive count predicate,
with all four physical cons graphs retained. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedScratchSwapTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open NumberedWindowInternalLiteralCount (permutation)

def ScratchPermutationFromAdjacentCons : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (a b tail ta tb ab ba : OTerm α),
    Nonempty (Derivation B Γ (consGraph ta a tail)) →
    Nonempty (Derivation B Γ (consGraph tb b tail)) →
    Nonempty (Derivation B Γ (consGraph ab a tb)) →
    Nonempty (Derivation B Γ (consGraph ba b ta)) →
    Nonempty (Derivation B Γ (programGraph permutation (suc z) ![ab,ba]))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedScratchSwapTargetsV1
