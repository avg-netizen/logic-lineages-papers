module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorRawTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleRawFreeProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleRawOldCalibrationProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepExtCalibrationProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedContextNumericProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasureNumericProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNamedLeafMeasureNumericProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxMeasureStepChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalChosenAuxMeasureCombineNumericProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedGrammarOptionNumericProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFactoredCoverChecks

/-! Installs the concrete typed constructor extension on the single shared lexical
tuple. The first installation only projects the already checked scalar and H
calibrations: its probe inputs were selected independently of raw. The final
installation uses those same inputs with the actual composite raw program.
No object-term rule is inferred from these numerical calibrations. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorRawProofV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowInternalFreshProbeDispatchOriginalWindowTargets (sourceWindow)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH)
open NumberedWindowInternalSparsePathAdvanceTargets (ActualRawCalibration)
open NumberedWindowInternalLiteralNormalizedAuxSyntaxProof (unitAuxSyntax)
open NumberedWindowInternalLiteralStrictMeasuredMemoTransportProof (selectedBiAuxType)
open NumberedWindowInternalLiteralStrictMeasuredScratchProof (measuredStrictCover)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open NumberedWindowInternalLiteralBiAuxBaseWindowLiftProof (joinedBiAuxBase)
open NumberedWindowInternalLiteralTypedMemoLeastLawsProof (memoFilteredLeast)
open NumberedWindowInternalLiteralBetaLeafProof (withBetaLeaf)
open NumberedWindowInternalLiteralAuxRootLeaf (leafAtAuxiliary)
open NumberedWindowInternalSparseCanonicalAddressThinDefinitions (addressScalar)
open NumberedWindowInternalLiteralFiniteScalarGuardProof (finiteCodes finiteScalar)
open NumberedWindowInternalCoverNamedLeafMeasureTargets (namedMeasureBase)
open NumberedWindowInternalCoverNamedLeafMeasureNumericProof (exact_CoverNamedLeafMeasureBase)
open NumberedWindowInternalFactoredCoverChecks (exact_FactoredCoverCalibration)
open NumberedWindowInternalAuxMeasureStepChecks (exact_PhysicalAuxMeasure)
open NumberedWindowInternalChosenAuxMeasureCombine (chosenCombine)
open NumberedWindowInternalChosenAuxMeasureCombineNumericProof (exact_ChosenAuxMeasureCombine)
open NumberedWindowInternalCoverSelectedGrammarOptionTargets (selectedGrammarOption)
open NumberedWindowInternalCoverSelectedGrammarOptionNumericProof (exact_SelectedGrammarOption)
open NumberedWindowInternalCoverSelectedGrammarAuxScratchMeasuredTargets (chosenMeasure)
open Paper16AccessibilityMilestoneStructuralStackTypedContextTargetsV1 (typedContextGuard)
open Paper16AccessibilityMilestoneStructuralStackTypedContextNumericProofV1 (exact_TypedContextGuardCalibrated)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (annType)
open Paper16AccessibilityMilestoneStructuralStackCoherentWindowTargetsV3 (lexicalBase finiteTypeProgram)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureTargetsV1 (actualTermMeasure)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureNumericProofV1 (exact_ConstructorMeasureColumns)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalCoherenceTargetsV1 (coherentBase)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1 (typedTermPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftTargetsV1 (zeroShiftSyntax)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftHit)
open Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixTargetsV1 (matrixBetaAt)
open Paper16AccessibilityMilestoneBetaTargetProgramLexicalCoherentFreshTargetsV3 (lexicalFormer)
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headFrontLeaf)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawInstallationTargetsV1 (typedStrictDualRaw)
open Paper16AccessibilityMilestoneConstructorStepExtTargetsV1 (constructorExt)
open Paper16AccessibilityMilestoneCommonTupleRawFreeProofV2 (exact_RawFreeTuple)
open Paper16AccessibilityMilestoneCommonTupleRawOldCalibrationProofV1 (exact_SelectedTypedRawCalibration)
open Paper16AccessibilityMilestoneConstructorStepExtCalibrationProofV1 (exact_ConstructorExtensionCalibration)
open Paper16AccessibilityMilestoneCommonTupleConstructorRawTargetsV2

theorem exact_ConstructorRawTuple : ConstructorRawTuple := by
  intro S K closed
  obtain ⟨tv,HV,F,Decl,DA,R,fallback,oldLeaf,tvFit,hvFit,declFit,annFit,fallbackFit,
    oldLeafFit,each⟩ := exact_RawFreeTuple S K closed
  refine ⟨tv,HV,F,Decl,DA,R,fallback,oldLeaf,tvFit,hvFit,declFit,annFit,fallbackFit,
    oldLeafFit,?_⟩
  intro X xFit
  obtain ⟨vaFit,uFit,coveredFit,sealedFit,wFit,lFit,reverse,ends,stable,selected,guards,
    fresh,headered,noGround,stored0,stored1,stored3,placed,placedApp,install⟩ := each X xFit
  let s := fixed S K
  let Pl := typedTermPrograms s F Decl DA R tv HV
  let Tg := selectedBiAuxType s (finiteTypeProgram s tv) tv
  let base := coherentBase (lexicalFormer s F Decl DA R tv HV) (lexicalBase Pl)
  let V := zeroShiftSyntax Pl.syntaxGuard tv
  let Va := unitAuxSyntax V tv
  let baseM := namedMeasureBase (actualTermMeasure fallback)
  let C := measuredStrictCover V tv baseM
  let Q := joinedAuxiliaryWindow s base Tg V tv baseM
  let Base := joinedBiAuxBase s X base Tg V tv baseM
  let L := memoFilteredLeast C Base s
  let U := matrixBetaAt Va (matrixShiftHit Va)
  let cv := typedContextGuard tv
  let i := finiteScalar (addressScalar cv tv Q L) (finiteCodes (sourceWindow K))
  let Qc := constructorProgramsAt S K i Q L
  let leaf := withBetaLeaf Va U (headFrontLeaf (leafAtAuxiliary oldLeaf))
  let rawOld := typedStrictDualRaw C s leaf (annType F Decl) base base Tg Va Tg
  have rawOldFit : ActualRawCalibration S.entries s rawOld :=
    exact_SelectedTypedRawCalibration S K closed C Va (annType F Decl) U base Tg oldLeaf
      vaFit uFit annFit oldLeafFit coveredFit sealedFit
  obtain ⟨Aold,hPold,_,_,_,_,hIold,_,_,_⟩ := install rawOld rawOldFit
  have iFit := Aold.calibrated.1
  rw [hIold] at iFit
  obtain ⟨_,_,_,_,_,_,_,hFit,_,_,_⟩ := Aold.installed.1
  rw [hPold] at hFit
  have mFit := exact_CoverNamedLeafMeasureBase (actualTermMeasure fallback)
    (exact_ConstructorMeasureColumns fallback fallbackFit).1
  have selectedMeasureFit := exact_PhysicalAuxMeasure baseM chosenCombine mFit
    exact_ChosenAuxMeasureCombine
  have cFit := exact_FactoredCoverCalibration Va (chosenMeasure baseM) selectedGrammarOption
    vaFit selectedMeasureFit exact_SelectedGrammarOption
  let raw := constructorExt S K C cv tv i Q L (chosenH placed (sourceWindow K)) Qc rawOld
  have rawFit : ActualRawCalibration S.entries s raw :=
    exact_ConstructorExtensionCalibration S K C cv tv i Q L
      (chosenH placed (sourceWindow K)) Qc rawOld closed
      (exact_TypedContextGuardCalibrated tv tvFit) tvFit iFit wFit lFit cFit hFit rfl rfl rawOldFit
  obtain ⟨A,hP,hTv,hCv,hRaw,hL,hI,hApp,hGuard,eachA⟩ := install raw rawFit
  exact ⟨vaFit,uFit,coveredFit,sealedFit,wFit,lFit,reverse,ends,stable,selected,guards,
    fresh,headered,noGround,stored0,stored1,stored3,placed,placedApp,A,rawFit,
    hP,hTv,hCv,hRaw,hL,hI,hApp,hGuard,eachA⟩

#print axioms exact_ConstructorRawTuple

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorRawProofV1
