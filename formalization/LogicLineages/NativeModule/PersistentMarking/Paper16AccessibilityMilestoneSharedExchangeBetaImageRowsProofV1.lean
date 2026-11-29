module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaImageRowsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaImageOperandsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaImageCompareProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonExistsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaImageRowsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonExistsProofV1 (exact_OpenLexicalSingletonTypedExists)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1 (matrixColumnReportRename)
open Paper16AccessibilityMilestoneSharedExchangeBetaImageOperandsProofV1 (exact_OpenActualBetaImageOperands)
open Paper16AccessibilityMilestoneSharedExchangeBetaImageRowsTargetsV1

open ID1Completion.InternalControlGraphSupportProof (programRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyProofV1 (exact_OpenLexicalInstanceSyntax)
open Paper16AccessibilityMilestoneSharedExchangeBetaImageCompareProofV1 (exact_OpenObservedBetaImageCompare)

attribute [local irreducible] programGraph

set_option Elab.async false in
set_option maxHeartbeats 220000 in
theorem exact_OpenActualBetaImageRows : OpenActualBetaImageRows := by
  intro S K F Decl DA R TV HV fallback s P V Va baseM Q M U declaration headers
    B α Γ ctx ty dom cod outside depth inside body result newInside newBody right
    outsideOK insideOK oldBeta mappedArg mappedBody mappedResult sourceQ
  let goal := programGraph U (suc right) ![newInside,newBody]
  obtain ⟨_,argLexical,bodyLexical⟩ :=
    exact_OpenActualBetaImageOperands S K F Decl DA R TV HV fallback headers B α Γ
      ctx ty dom cod newInside newBody sourceQ
  have mappedOK : D B Γ (unary Va (suc z) newInside) :=
    exact_OpenLexicalInstanceSyntax s F Decl DA R TV HV ctx newInside dom argLexical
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
  have prior : D B Δ (programGraph U (suc r) ![b,t]) := by
    simpa only [programRename,binaryInputsRename,sucRelabel,r,b,t] using renameInto oldBeta j Δ keep
  have left : D B Δ (matrixColumnReport true M a d r p) := by
    simpa only [matrixColumnReportRename] using renameInto mappedResult j Δ keep
  have second : D B Δ (matrixColumnReport true M a (suc d) t t') := by
    simpa only [matrixColumnReportRename,sucRelabel] using renameInto mappedBody j Δ keep
  have run : D B Δ (programGraph U (suc p) ![c,t']) :=
    exact_OpenObservedBetaImageCompare F Decl TV HV B β Δ a d b t r c t' observed p
      outsideAt insideAt mappedAt prior nextBeta link second left
  simpa only [goal,programRename,binaryInputsRename,sucRelabel,p,c,t'] using run

#print axioms exact_OpenActualBetaImageRows

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaImageRowsProofV1
