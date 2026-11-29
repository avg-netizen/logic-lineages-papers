module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleNumberedStampTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedNumberedSourceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedHeadIntroProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalLambdaSourceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixLambdaProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCoherentErasureProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierShapeLeafProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextLexicalRawReportsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLexicalFormerHeadGrammarProofV1
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowOriginalFixedSettingsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNumberedLayerOpenDataProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralStrictMeasuredMemoTransportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

/-! Actual lexical reconstruction and measured replay for every intermediate
numbered label. Frozen target2f4c3d8fb1929fccd9c32e11c2e5cc9cb8fdb0100e6167c7b5ccccb3bbec4ae1. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleNumberedStampProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open NumberedWindowInternalCoverNumberedLayerTargets (numberedTerm)
open NumberedWindowInternalCoverNumberedLayerOpenDataProof (numberedRename)
open NumberedWindowInternalCoverNamedLeafMeasureTargets (namedMeasureBase)
open NumberedWindowInternalLiteralStrictMeasuredMemoTransportProof (selectedBiAuxType)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (lexicalReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedNumberedSourceProofV1 (exact_OpenLexicalTypedNumberedSource)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedHeadIntroProofV1 (exact_OpenLexicalTypedNumberedIntro)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalLambdaSourceProofV1 (exact_OpenLexicalTypeTransport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixLambdaProofV1 (lexicalReportRename)
open Paper16AccessibilityMilestoneStructuralStackCoherentErasureProofV1 (exact_CoherentWindowErasure)
open Paper16AccessibilityMilestoneCarrierShapeLeafProofV2 (exact_UnitAuxSyntaxHeaders)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextLexicalRawReportsProofV1 (exact_OpenLexicalMeasuredRawReports)
open Paper16AccessibilityMilestoneBetaTargetProgramLexicalFormerHeadGrammarProofV1 (exact_FixedHeadResultGrammar)
open NumberedWindowOriginalFixedSettingsProof (exact_FixedGrammarTypeInclusion)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureTargetsV1 (actualTermMeasure)
open Paper16AccessibilityMilestoneBetaTargetProgramLexicalCoherentFreshTargetsV3 (lexicalFormer)
open Paper16AccessibilityMilestoneCommonTupleNumberedStampTargetsV2

attribute [local irreducible] programGraph

theorem exact_OpenLexicalNumberedStamp : OpenLexicalNumberedStamp := by
  intro s F Decl DA R TV HV B α Γ ctx parentTy head writtenTy fromStamp toStamp bs es Pl source
  apply exact_OpenLexicalTypedNumberedSource s F Decl DA R TV HV B α Γ ctx head writtenTy fromStamp bs es parentTy _ source
  intro β j Δ fieldTypes extraTypes keep sameTy headReports typeReports declared typedBase typedExtras
  rw [lexicalReportRename,numberedRename]
  have built := exact_OpenLexicalTypedNumberedIntro s F Decl DA R TV HV B β Δ
    (ctx.relabel j) (head.relabel j) (writtenTy.relabel j) (toStamp.relabel j) (bs.relabel j) (es.relabel j)
    fieldTypes extraTypes headReports typeReports declared typedBase typedExtras
  exact exact_OpenLexicalTypeTransport Pl B β Δ (ctx.relabel j)
    (numberedTerm (head.relabel j) (writtenTy.relabel j) (toStamp.relabel j) (bs.relabel j) (es.relabel j))
    (writtenTy.relabel j) (parentTy.relabel j) (sameTy.map symm) built

theorem exact_OpenNumberedStampWindow : OpenNumberedStampWindow := by
  intro S K F Decl DA R TV HV fallback s Pl V Q declaration headers B α Γ ctx parentTy head writtenTy
    fromStamp toStamp bs es source
  let baseM := namedMeasureBase (actualTermMeasure fallback)
  let old := lexicalFormer s F Decl DA R TV HV
  have original := exact_CoherentWindowErasure s F Decl DA R HV V TV baseM old
    (exact_UnitAuxSyntaxHeaders V TV headers) B α Γ ctx parentTy
    (numberedTerm head writtenTy fromStamp bs es) source
  have changed := exact_OpenLexicalNumberedStamp s F Decl DA R TV HV B α Γ ctx parentTy head writtenTy
    fromStamp toStamp bs es original
  exact (exact_OpenLexicalMeasuredRawReports s (exact_FixedGrammarTypeInclusion S K)
    F Decl DA R TV HV fallback (exact_FixedHeadResultGrammar S K Decl declaration) B α Γ ctx parentTy
    (numberedTerm head writtenTy toStamp bs es) changed).1

#print axioms exact_OpenLexicalNumberedStamp
#print axioms exact_OpenNumberedStampWindow
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleNumberedStampProofV1
