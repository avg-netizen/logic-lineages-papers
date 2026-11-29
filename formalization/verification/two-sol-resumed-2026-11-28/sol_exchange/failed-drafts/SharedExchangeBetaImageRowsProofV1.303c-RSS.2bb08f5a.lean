module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaImageRowsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaImageOperandsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaSingletonZeroProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixPositiveProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonExistsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLexicalFormerHeadGrammarProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierShapeLeafProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextLexicalRawReportsProofV1
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowOriginalFixedSettingsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaImageRowsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalControlGraphSupportProof (programRename outputTransport)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSupportProof (congSuc symm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowOriginalFixedSettingsProof (exact_FixedGrammarTypeInclusion)
open Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixPositiveProofV1 (exact_OpenInstalledMatrixPositive)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonExistsProofV1 (exact_OpenLexicalSingletonTypedExists)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1 (matrixColumnReportRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftHit)
open Paper16AccessibilityMilestoneBetaTargetProgramLexicalFormerHeadGrammarProofV1 (exact_FixedHeadResultGrammar)
open Paper16AccessibilityMilestoneCarrierShapeLeafProofV2 (exact_UnitAuxSyntaxHeaders)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextLexicalRawReportsProofV1 (exact_OpenLexicalMeasuredRawReports)
open Paper16AccessibilityMilestoneSharedExchangeBetaImageOperandsProofV1 (exact_OpenActualBetaImageOperands)
open Paper16AccessibilityMilestoneSharedExchangeBetaImageRowsTargetsV1
open Paper16AccessibilityMilestoneSharedExchangeBetaSingletonZeroProofV1 (exact_OpenLexicalSingletonTwoOrderAtZero)

attribute [local irreducible] programGraph

set_option maxHeartbeats 420000 in
theorem exact_OpenActualBetaImageRows : OpenActualBetaImageRows := by
  intro S K F Decl DA R TV HV fallback s P V Va baseM Q M U declaration headers
    B α Γ ctx ty dom cod outside depth inside body result newInside newBody right
    outsideOK insideOK oldBeta mappedArg mappedBody mappedResult sourceQ
  let goal := programGraph U (suc right) ![newInside,newBody]
  obtain ⟨_,argLexical,bodyLexical⟩ :=
    exact_OpenActualBetaImageOperands S K F Decl DA R TV HV fallback headers B α Γ
      ctx ty dom cod newInside newBody sourceQ
  have mappedOK : D B Γ (unary Va (suc z) newInside) :=
    (exact_OpenLexicalMeasuredRawReports s (exact_FixedGrammarTypeInclusion S K) F Decl DA R TV HV fallback
      (exact_FixedHeadResultGrammar S K Decl declaration) B α Γ ctx dom newInside argLexical).2.2.2
  let headerVa := exact_UnitAuxSyntaxHeaders V TV headers
  have oldFirst : D B Γ (matrixColumnReport true M inside z body result) :=
    exact_OpenInstalledMatrixPositive Va (matrixShiftHit Va) headerVa B α Γ inside body result oldBeta
  refine exact_OpenLexicalSingletonTypedExists s F Decl DA R TV HV B α Γ
    ctx dom newInside newBody cod goal argLexical bodyLexical ?_
  intro β j Δ observed keep nextBeta _
  let a := outside.relabel j
  let b := inside.relabel j
  let c := newInside.relabel j
  let t := body.relabel j
  let t' := newBody.relabel j
  let d := depth.relabel j
  let r := result.relabel j
  let p := right.relabel j
  have outsideAt : D B Δ (unary Va (suc z) a) := by
    simpa only [unaryRename,sucRelabel,zRelabel] using renameInto outsideOK j Δ keep
  have insideAt : D B Δ (unary Va (suc z) b) := by
    simpa only [unaryRename,sucRelabel,zRelabel] using renameInto insideOK j Δ keep
  have mappedAt : D B Δ (unary Va (suc z) c) := by
    simpa only [unaryRename,sucRelabel,zRelabel] using renameInto mappedOK j Δ keep
  have link : D B Δ (matrixColumnReport true M a d b c) := by
    simpa only [matrixColumnReportRename] using renameInto mappedArg j Δ keep
  have first : D B Δ (matrixColumnReport true M b z t r) := by
    simpa only [matrixColumnReportRename,zRelabel] using renameInto oldFirst j Δ keep
  have left : D B Δ (matrixColumnReport true M a d r p) := by
    simpa only [matrixColumnReportRename] using renameInto mappedResult j Δ keep
  have second : D B Δ (matrixColumnReport true M a (suc d) t t') := by
    simpa only [matrixColumnReportRename,sucRelabel] using renameInto mappedBody j Δ keep
  have last : D B Δ (matrixColumnReport true M c z t' observed) :=
    exact_OpenInstalledMatrixPositive Va (matrixShiftHit Va) headerVa B β Δ c t' observed nextBeta
  have comparison := exact_OpenLexicalSingletonTwoOrderAtZero F Decl TV HV B β Δ t a b c d r p t' observed
    outsideAt insideAt mappedAt link first left second last
  have equal := comparison.map symm
  have run : D B Δ (programGraph U (suc p) ![c,t']) :=
    outputTransport U (suc observed) (suc p) ![c,t'] (equal.map congSuc) nextBeta
  simpa only [goal,programRename,binaryInputsRename,sucRelabel,p,c,t'] using run

#print axioms exact_OpenActualBetaImageRows

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaImageRowsProofV1
