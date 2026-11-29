module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatCutTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatSortProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalDirectCoreIntroProof
import LogicLineages.PersistentMarking.NumberedWindowInternalDirectInsertedIntroProof
import LogicLineages.PersistentMarking.NumberedWindowInternalDirectRawBoundaryIntroProof
import LogicLineages.PersistentMarking.NumberedWindowInternalDirectRawSourceIntroProof
import LogicLineages.PersistentMarking.NumberedWindowInternalDirectRawTargetIntroProof
import LogicLineages.PersistentMarking.NumberedWindowInternalDirectTargetMapLocalIntroProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFunctionalRawRepackProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralCountEquivalenceProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseParsedFoldSyntaxProof

/-! Frozen 238763c6. Supply all four fields of the original direct cut from
the actual mapped source/target partitions and already constructed scan. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatCutProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalApplicationValidityStackAppend (append)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalDirectCoreIntroProof (exact_OriginalDCoreFromCut)
open NumberedWindowInternalDirectInsertedIntroProof (exact_OriginalRawScanIntro)
open NumberedWindowInternalDirectRawBoundaryIntroProof (exact_OriginalRawBoundaryFromReports)
open NumberedWindowInternalDirectRawSourceIntroProof (exact_OriginalRawSourceFromDecoded)
open NumberedWindowInternalDirectRawTargetIntroProof (exact_OriginalRawTargetFromReports)
open NumberedWindowInternalDirectSourcePartitionRawTargets (sourceTape observePartition appendKeptRemoved)
open NumberedWindowInternalDirectTargetMapLocalIntroProof (exact_OpenRawTargetProjectionIntro)
open NumberedWindowInternalFunctionalRawRepackProof (repackGraph exact_FunctionalRawRepackParser)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalLiteralCountEquivalenceProof (exact_LiteralObserverTransitivity)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalScratchAppendOpenTargets (appendGraph)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalSparseParsedFoldSyntaxProof (positiveGraph)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneWrappedJoinedStatCutTargetsV1
open Paper16AccessibilityMilestoneWrappedJoinedStatSortProofV1 (exact_OpenStatSortedPermutation)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem parserOfRepack (raw scratch : OTerm α) (read : D B Γ (repackGraph raw scratch)) :
    D B Γ (unary parser (suc scratch) raw) := by
  simpa only [positiveGraph,unary] using exact_FunctionalRawRepackParser raw scratch read

private theorem observeFromAppend (src kept removed joined : OTerm α)
    (appended : D B Γ (appendGraph joined kept removed))
    (compare : D B Γ (programGraph permutation (suc z) ![src,joined])) :
    D B Γ (programGraph (observePartition permutation) (suc z) (sourceTape src kept removed)) := by
  let xs := sourceTape src kept removed
  have app : D B Γ (programGraph appendKeptRemoved joined xs) := by
    apply compositionValue append ![.projection 1,.projection 2] joined xs ![kept,removed] appended
    intro k
    exact Fin.cases (projectionValue 1 xs) (Fin.cases (projectionValue 2 xs) (fun l => Fin.elim0 l)) k
  apply compositionValue permutation ![.projection 0,appendKeptRemoved] (suc z) xs ![src,joined] compare
  intro k
  exact Fin.cases (projectionValue 0 xs) (Fin.cases app (fun l => Fin.elim0 l)) k

theorem exact_OpenStatDCoreFromScans : OpenStatDCoreFromScans := by
  intro i path B α Γ source target kept removed inserted mappedSource mappedTarget sortedSource sortedTarget
    keptKeys removedKeys addedKeys leftKeys rightKeys added rowCap rowScratch count rowBound head tail p
    sortSource sortTarget typedSource typedTarget srcPacked dstPacked keptPacked removedPacked removedNonempty insertedData
  have first := exact_LiteralObserverTransitivity sortedSource mappedSource leftKeys
    (exact_OpenStatSortedPermutation B α Γ mappedSource sortedSource sortSource) p.sourcePermutation
  have second := exact_LiteralObserverTransitivity sortedTarget mappedTarget rightKeys
    (exact_OpenStatSortedPermutation B α Γ mappedTarget sortedTarget sortTarget) p.targetPermutation
  have srcRead := parserOfRepack source sortedSource srcPacked
  have dstRead := parserOfRepack target sortedTarget dstPacked
  have keptRead := parserOfRepack kept keptKeys keptPacked
  have removedRead := parserOfRepack removed removedKeys removedPacked
  obtain ⟨facts⟩ := insertedData
  have insRead := parserOfRepack inserted rowScratch ⟨Derivation.conjunctionLeft facts⟩
  have scanned := Derivation.conjunctionRight facts
  have insertedTargets := exact_OpenRawTargetProjectionIntro B α Γ inserted rowScratch addedKeys insRead
    ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight scanned)⟩
  exact exact_OriginalDCoreFromCut i path permutation source target kept removed inserted
    { scalarBoundary := exact_OriginalRawBoundaryFromReports i source target removed
        sortedSource sortedTarget removedKeys head tail ⟨⟨srcRead,dstRead,removedRead⟩,typedSource,typedTarget,removedNonempty⟩
      sourceObserver := exact_OriginalRawSourceFromDecoded (observePartition permutation)
        source kept removed sortedSource keptKeys removedKeys ⟨srcRead,keptRead,removedRead⟩
        (observeFromAppend sortedSource keptKeys removedKeys leftKeys p.sourceAppend first)
      targetObserver := exact_OriginalRawTargetFromReports permutation target kept inserted
        sortedTarget keptKeys addedKeys rightKeys dstRead keptRead insertedTargets p.targetAppend second
      insertionScan := exact_OriginalRawScanIntro path inserted removed rowScratch insRead
        ⟨Derivation.conjunctionLeft scanned⟩ }

#print axioms exact_OpenStatDCoreFromScans

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatCutProofV1
