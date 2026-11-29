module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatRankRootPathTargetsV1

/-! Strip the original beta/head and disjoint recipe masks at tag four
while retaining the actual positive original auxiliary-guarded tape. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatRankLeafReadTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralAuxRootLeaf (leafAtAuxiliary)
open NumberedWindowInternalLiteralBetaLeafProof (withBetaLeaf)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsClosedFrontTargetsV1 (fAbsClosedFrontLeaf)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkTargetsV1 (labelFrontLeaf)
open Paper16AccessibilityMilestoneSharedExchangeTransparentFAbsTargetsV1 (transparentFAbsLeaf)
open Paper16AccessibilityMilestoneSharedExchangeTransparentSelectTargetsV2 (guardedTransparentSelectLeaf)
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headFrontLeaf)
open Paper16AccessibilityMilestoneWrappedJoinedCopyFrontTargetsV1 (copyFrontLeaf)
open Paper16AccessibilityMilestoneWrappedJoinedSelectFrontTargetsV1 (selectFrontLeaf)
open Paper16AccessibilityMilestoneWrappedJoinedStatFrontTargetsV1 (statFrontLeaf)
open Paper16AccessibilityMilestoneWrappedJoinedStatMarkMaskTargetsV1 (statMarkFrontLeaf)
open Paper16AccessibilityMilestoneWrappedJoinedStatRankTargetsV1 (statRankFrontLeaf)

def OpenStatRankLeafThroughHead : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (Va Ann Decl : Program 1) (U : Program 2) (replayBase : Nat → Program 3),
    let ranked := statRankFrontLeaf S K (statMarkFrontLeaf Decl (statFrontLeaf replayBase))
    let fabs := transparentFAbsLeaf Va ranked
    let leaves := copyFrontLeaf S K (selectFrontLeaf Ann K (guardedTransparentSelectLeaf Va Ann K fabs))
    let decorated := fAbsClosedFrontLeaf Va (labelFrontLeaf (leafAtAuxiliary leaves))
    let leaf := withBetaLeaf Va U (headFrontLeaf decorated)
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (q payload r : OTerm α),
      D B Γ (bit (leafAtAuxiliary leaf 4) ![q,payload,r]) →
      D B Γ (bit (leafAtAuxiliary (leafAtAuxiliary ranked) 4) ![q,payload,r])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatRankLeafReadTargetsV1
