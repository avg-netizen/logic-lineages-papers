module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBagsOpenTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatFrontMasksTargetsV1

/-! The actual compiled raw tag-4 source opens all original physical
partition data, including both permutations and the per-added owner scan. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatPhysicalSourceTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralAuxRootLeaf (leafAtAuxiliary)
open NumberedWindowInternalLiteralRootDispatchNumericProof (guard)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open Paper16AccessibilityMilestoneWrappedJoinedStatBagsTargetsV1 (PhysicalStatBagReads PhysicalStatBags)
open Paper16AccessibilityMilestoneWrappedJoinedStatFrontTargetsV1 (statFrontLeaf)
open Paper16AccessibilityMilestoneWrappedJoinedStatMarkMaskTargetsV1 (statMarkFrontLeaf statMarkPair)
open Paper16AccessibilityMilestoneWrappedJoinedStatRankTargetsV1 (statRankFrontLeaf physicalStatRankMask)
open Paper16AccessibilityMilestoneWrappedJoinedStatRemovedScanTargetsV1 (allStatRemoved)
open Paper16AccessibilityMilestoneWrappedJoinedStatShapeTargetsV1 (PhysicalStatShape)

def OpenStatPhysicalSource : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (Decl : Program 1) (origin leaf : Nat → Program 3),
    leaf 4 = leafAtAuxiliary (statRankFrontLeaf S K (statMarkFrontLeaf Decl (statFrontLeaf origin))) 4 →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (q payload r : OTerm α) (goal : Formula α),
      D B Γ (bit (guard 4 1) ![q,payload,r]) →
      D B Γ (bit (leafAtAuxiliary leaf 4) ![q,payload,r]) →
      (∀ (β : Type) (j : α → β) (Δ : List (Formula β))
        (f ann label base extras g target part kept removed added src dst ks rs ads left right : OTerm β),
        (∀ p ∈ Γ, p.relabel j ∈ Δ) →
        PhysicalStatShape B Δ (q.relabel j) (payload.relabel j) (r.relabel j)
          f ann label base extras g target part kept removed added →
        PhysicalStatBagReads B Δ base target kept removed added src dst ks rs ads left right →
        PhysicalStatBags B Δ src dst rs left right →
        D B Δ (programGraph (allStatRemoved (statMarkPair Decl)) (suc z) ![ads,rs]) →
        D B Δ (programGraph (physicalStatRankMask S K) (suc z) ![q.relabel j,payload.relabel j,r.relabel j]) →
        D B Δ (goal.relabel j)) → D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatPhysicalSourceTargetsV1
