module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalClosedHeadsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalArgsNilProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedOrdinarySourceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedNumberedSourceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedHeadIntroProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixTypedRetapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixLambdaProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalLambdaSourceProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserThinOpenConsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedGrammarOrdinaryOwnTermPartProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNumberedLayerOpenDataProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalClosedHeadsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open ID1Completion.InternalTagArithmeticSyntaxProof (zRelabel)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (z)
open NumberedWindowInternalSparseFieldParserThinOpenConsProof (exact_OriginalSparseParserNil)
open NumberedWindowInternalCoverSelectedGrammarOrdinaryOwnTargets (ordinaryKey)
open NumberedWindowInternalCoverSelectedGrammarOrdinaryOwnTermPartProof (ordinaryRename)
open NumberedWindowInternalCoverNumberedLayerTargets (numberedTerm)
open NumberedWindowInternalCoverNumberedLayerOpenDataProof (numberedRename)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (annType annArgs)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalArgsNilProofV1 (exact_OpenLexicalNilColumns)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1 (typedArgsPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (lexicalReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixLambdaProofV1 (lexicalReportRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixTypedRetapeProofV1 (exact_OpenLexicalEmptyRequirementContext)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedOrdinarySourceProofV1 (exact_OpenLexicalTypedOrdinarySource)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedNumberedSourceProofV1 (exact_OpenLexicalTypedNumberedSource)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedHeadIntroProofV1
  (exact_OpenLexicalTypedOrdinaryIntro exact_OpenLexicalTypedNumberedIntro)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalLambdaSourceProofV1 (exact_OpenLexicalTypeTransport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalClosedHeadsTargetsV1

attribute [local irreducible] programGraph

set_option maxHeartbeats 500000 in
theorem exact_OpenLexicalClosedOrdinary : OpenLexicalClosedOrdinary := by
  intro s F Decl DA R TV HV B α Γ ctx head ty P source
  let A := typedArgsPrograms s F Decl DA R TV HV
  let goal := lexicalReport P z (ordinaryKey head z) ty
  apply exact_OpenLexicalTypedOrdinarySource s F Decl DA R TV HV B α Γ ctx head z ty goal source
  intro β j Δ tys _ headOK result declaration args
  simp only [zRelabel] at args
  have empty := (exact_OpenLexicalNilColumns R (annType F Decl) (annArgs F Decl) DA B β Δ).2
  have typed : D B Δ (lexicalReport A z z tys) :=
    exact_OpenLexicalEmptyRequirementContext A B β Δ (ctx.relabel j) z z tys z
      args empty exact_OriginalSparseParserNil
  simp only [goal,lexicalReportRename,ordinaryRename,zRelabel]
  exact exact_OpenLexicalTypedOrdinaryIntro s F Decl DA R TV HV B β Δ z
    (head.relabel j) z (ty.relabel j) tys headOK result declaration typed

set_option maxHeartbeats 500000 in
theorem exact_OpenLexicalClosedNumbered : OpenLexicalClosedNumbered := by
  intro s F Decl DA R TV HV B α Γ ctx head ty mark reported P source
  let A := typedArgsPrograms s F Decl DA R TV HV
  let goal := lexicalReport P z (numberedTerm head ty mark z z) reported
  apply exact_OpenLexicalTypedNumberedSource s F Decl DA R TV HV B α Γ ctx head ty mark z z reported goal source
  intro β j Δ tys ets _ same headOK declaredTy declaration base extras
  simp only [zRelabel] at base extras
  have empty := (exact_OpenLexicalNilColumns R (annType F Decl) (annArgs F Decl) DA B β Δ).2
  have replay := fun (t : _) (old : D B Δ (lexicalReport A (ctx.relabel j) z t)) =>
    exact_OpenLexicalEmptyRequirementContext A B β Δ (ctx.relabel j) z z t z
      old empty exact_OriginalSparseParserNil
  let h := head.relabel j
  let t := ty.relabel j
  let m := mark.relabel j
  let raw := numberedTerm h t m z z
  have typed := exact_OpenLexicalTypedNumberedIntro s F Decl DA R TV HV B β Δ z h t m z z tys ets
    headOK declaredTy declaration (replay tys base) (replay ets extras)
  simp only [goal,lexicalReportRename,numberedRename,zRelabel]
  exact exact_OpenLexicalTypeTransport P B β Δ z raw t (reported.relabel j) (same.map symm) typed

#print axioms exact_OpenLexicalClosedOrdinary
#print axioms exact_OpenLexicalClosedNumbered

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalClosedHeadsProofV1
