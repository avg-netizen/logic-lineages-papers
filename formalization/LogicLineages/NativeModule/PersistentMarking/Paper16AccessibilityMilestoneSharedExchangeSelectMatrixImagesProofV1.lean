module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectMatrixImagesTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeIndexedScratchMapProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeScratchMapMemberProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixScratchParserProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedApplicationProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedHeadsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestPredecessorProof

/-! Frozen target SHA-256 `00d4d1c6512ae11734de2589fa7e5f78881482e83eb06260cc1830184acf3327`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectMatrixImagesProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalControlGraphSupportProof (compositionValue programRename outputTransport valueUnique)
open ID1Completion.InternalEqualityTest (predecessor)
open ID1Completion.InternalEqualityTestPredecessorProof (predecessorSuccessor)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSupportProof (congSuc)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1
  (exact_MatrixColumnReports matrixColumnReportRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedApplicationProofV1 (exact_MatrixProjectedApplication)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedHeadsProofV1 (exact_MatrixProjectedNumbered)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixScratchParserProofV2 (exact_MatrixScratchParser)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixScratchParserTargetsV2 (matrixScratchEntry)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapTargetsV1 (scratchMap)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1 (singletonMatrixValue)
open Paper16AccessibilityMilestoneSharedExchangeIndexedScratchMapProofV1 (exact_OpenIndexedScratchMapChoice)
open Paper16AccessibilityMilestoneSharedExchangeScratchMapMemberProofV1 (exact_OpenScratchMapMemberImage)
open Paper16AccessibilityMilestoneSharedExchangeSelectMatrixImagesTargetsV1
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andI andL andR)
open Paper16AccessibilityMilestoneWrappedJoinedSelectPrefixTermsTargetsV1
  (rawSelectPrefixTerm rawSelectApplyTerm rawSelectOwnerTerm)
open SourceComputabilityFormulaSupportProof (numeral)
open Spine (ArrowPrefix)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem positiveEntry (M : Program 3) (arg depth picked image : OTerm α)
    (kept : D B Γ (programGraph (matrixScratchEntry M) image ![arg,depth,picked])) :
    D B Γ (matrixColumnReport true M arg depth picked image) := by
  let goal := matrixColumnReport true M arg depth picked image
  apply exact_MatrixColumnReports true M B α Γ arg depth picked goal
  intro β j Δ out survive report
  let xs : Fin 3 → OTerm β := ![arg.relabel j,depth.relabel j,picked.relabel j]
  have retained := renameInto kept j Δ survive
  simp only [programRename,tripleInputsRename] at retained
  have produced : D B Δ (programGraph (matrixScratchEntry M) out xs) := by
    apply compositionValue predecessor (fun _ : Fin 1 => singletonMatrixValue M) out xs
      ![suc out] (predecessorSuccessor out)
    intro i
    obtain rfl := Fin.eq_zero i
    exact report
  have agree := valueUnique (matrixScratchEntry M) out (image.relabel j) xs produced retained
  simp only [goal,matrixColumnReportRename]
  exact outputTransport (singletonMatrixValue M) (suc out) (suc (image.relabel j)) xs (agree.map congSuc) report

theorem exact_OpenIndexedMatrixChoice : OpenIndexedMatrixChoice := by
  intro M B α Γ arg depth index source mapped decoded decodedImage tail target picked image
    matrix srcParse dstParse srcDrop dstDrop srcPick dstPick srcMember
  let P := matrixScratchEntry M
  have scratch : D B Γ (programGraph (scratchMap P) decodedImage ![decoded,arg,depth]) :=
    (exact_MatrixScratchParser M B α Γ source arg depth decoded mapped decodedImage
      (andI srcParse matrix)).mpr dstParse
  have chosen := exact_OpenIndexedScratchMapChoice P B α Γ arg depth index decoded decodedImage tail target
    picked image (andI scratch (andI srcDrop dstDrop)) srcPick dstPick
  have member := exact_OpenScratchMapMemberImage P B α Γ arg depth decoded decodedImage picked image
    srcMember scratch (andL chosen)
  exact andI (positiveEntry M arg depth picked image (andL chosen)) (andI (andR chosen) member)

theorem exact_OpenMatrixSelectPrefix : OpenMatrixSelectPrefix := by
  intro M domains τ B α Γ arg depth f k bs es bs' es' picked image bsRun esRun source
  induction domains generalizing picked image with
  | nil => exact source
  | cons dom tail ih =>
    let T := ArrowPrefix tail τ
    let a := rawSelectOwnerTerm f k bs es dom
    let b := rawSelectOwnerTerm f k bs' es' dom
    let h := rawSelectApplyTerm dom T picked a
    let h' := rawSelectApplyTerm dom T image b
    have owner : D B Γ (matrixColumnReport true M arg depth a b) :=
      exact_MatrixProjectedNumbered M B α Γ arg depth f (numeral (encodeTy dom)) k bs es bs' es' bsRun esRun
    have apply : D B Γ (matrixColumnReport true M arg depth h h') :=
      exact_MatrixProjectedApplication M B α Γ arg depth (numeral (encodeTy dom)) (numeral (encodeTy T))
        picked a image b source owner
    exact ih h h' apply

#print axioms exact_OpenIndexedMatrixChoice
#print axioms exact_OpenMatrixSelectPrefix

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectMatrixImagesProofV1
