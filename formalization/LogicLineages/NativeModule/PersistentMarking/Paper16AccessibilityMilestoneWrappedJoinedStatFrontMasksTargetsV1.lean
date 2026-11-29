module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatFrontTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatMarkMaskTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatRankTargetsV1

/-! The actual tag-4 leaf reports its original physical Stat masks through
both auxiliary filters of the selected rank-replay tuple. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatFrontMasksTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralAuxRootLeaf (leafAtAuxiliary)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open Paper16AccessibilityMilestoneWrappedJoinedStatBagsTargetsV1 (rawStatBagsCheck)
open Paper16AccessibilityMilestoneWrappedJoinedStatFrontTargetsV1 (statFrontLeaf)
open Paper16AccessibilityMilestoneWrappedJoinedStatMarkMaskTargetsV1 (statMarkFrontLeaf rawStatMarkCheck)
open Paper16AccessibilityMilestoneWrappedJoinedStatRankTargetsV1 (statRankFrontLeaf physicalStatRankMask)
open Paper16AccessibilityMilestoneWrappedJoinedStatShapeTargetsV1 (rawStatShapeCheck)

def OpenStatFrontMasks : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (Decl : Program 1) (origin leaf : Nat → Program 3),
    leaf 4 = leafAtAuxiliary (statRankFrontLeaf S K (statMarkFrontLeaf Decl (statFrontLeaf origin))) 4 →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (q payload r : OTerm α),
      D B Γ (bit (leafAtAuxiliary leaf 4) ![q,payload,r]) →
      D B Γ (programGraph rawStatShapeCheck (suc z) ![q,payload,r]) ∧
      D B Γ (programGraph rawStatBagsCheck (suc z) ![q,payload,r]) ∧
      D B Γ (programGraph (rawStatMarkCheck Decl) (suc z) ![q,payload,r]) ∧
      D B Γ (programGraph (physicalStatRankMask S K) (suc z) ![q,payload,r])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatFrontMasksTargetsV1
