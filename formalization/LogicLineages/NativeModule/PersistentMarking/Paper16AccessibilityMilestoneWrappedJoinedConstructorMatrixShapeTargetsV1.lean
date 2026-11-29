module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorSlotTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedHeadsTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1

/-! The actual singleton matrix keeps the constructor metadata and the shared fixed list. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedConstructorMatrixShapeTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneCommonTupleConstructorSlotTargetsV1 (slotParent)

def OpenConstructorSlotMatrixImages : Prop :=
  ∀ (M : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (numbered extras : Bool)
    (input depth h written stamp fixed left right ml mr observedLeft observedRight : OTerm α) (goal : Formula α),
    D B Γ (matrixColumnReport true M input depth (slotParent numbered extras h written stamp fixed left) observedLeft) →
    D B Γ (matrixColumnReport true M input depth (slotParent numbered extras h written stamp fixed right) observedRight) →
    D B Γ (matrixColumnReport false M input depth left ml) →
    D B Γ (matrixColumnReport false M input depth right mr) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (mf : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      (if numbered then D B Δ (matrixColumnReport false M (input.relabel j) (depth.relabel j) (fixed.relabel j) mf)
        else True) →
      D B Δ (eqn (observedLeft.relabel j)
        (slotParent numbered extras (h.relabel j) (written.relabel j) (stamp.relabel j) mf (ml.relabel j))) →
      D B Δ (eqn (observedRight.relabel j)
        (slotParent numbered extras (h.relabel j) (written.relabel j) (stamp.relabel j) mf (mr.relabel j))) →
      D B Δ (goal.relabel j)) →
    D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedConstructorMatrixShapeTargetsV1
