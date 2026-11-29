module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatInsertedListTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatMappedBagsTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatSortTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalDirectCoreTargets

/-! Combine actual canonical coordinate sorting, mapped physical partitions and
the constructed insertion rows at the unchanged tag-5 direct checker. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatCutTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open ID1Completion.SourceComputabilityCompletion.OriginalNumericListSort (sort)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalDirectBoundaryGuardsTargets (typedScratch)
open NumberedWindowInternalDirectCoreTargets (dCore)
open NumberedWindowInternalDirectSourcePartitionRawTargets (sourceTape)
open NumberedWindowInternalDirectWitnessEnvelopeTargets (tripleTerm)
open NumberedWindowInternalFunctionalRawRepackProof (repackGraph)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneWrappedJoinedStatInsertedListTargetsV2 (StatInsertListData)
open Paper16AccessibilityMilestoneWrappedJoinedStatMappedBagsTargetsV1 (StatMappedPermutations)

def OpenStatDCoreFromScans : Prop :=
  ∀ (i : Program 1) (path : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (source target kept removed inserted mappedSource mappedTarget sortedSource sortedTarget
      keptKeys removedKeys addedKeys leftKeys rightKeys added rowCap rowScratch count rowBound
      head tail : OTerm α),
    StatMappedPermutations B Γ mappedSource mappedTarget keptKeys removedKeys addedKeys leftKeys rightKeys →
    D B Γ (unary sort sortedSource mappedSource) → D B Γ (unary sort sortedTarget mappedTarget) →
    D B Γ (unary (typedScratch i) (suc z) sortedSource) →
    D B Γ (unary (typedScratch i) (suc z) sortedTarget) →
    D B Γ (repackGraph source sortedSource) → D B Γ (repackGraph target sortedTarget) →
    D B Γ (repackGraph kept keptKeys) → D B Γ (repackGraph removed removedKeys) →
    D B Γ (consGraph removedKeys head tail) →
    D B Γ (StatInsertListData path added addedKeys removed rowCap rowScratch inserted count rowBound) →
    D B Γ (programGraph (dCore i path permutation) (suc z)
      (sourceTape source (tripleTerm 5 kept removed inserted) target))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatCutTargetsV1
