module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLexicalMeasuredFreshTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSeedSelectionTargetsV3

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLexicalMeasuredSelectionTargetsV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowInternalSparseAddressPositiveCalibrationTargets (ActualTypeGuard)
open NumberedWindowInternalSparseTypedRawTargets (ActualRawSyntax)
open NumberedWindowInternalAuxWindowMemoTargets (IntrinsicWindowCalibrated)
open NumberedWindowInternalCoverNamedLeafMeasureTargets (namedMeasureBase)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (DeclarationTypeFit AnnotationTypeFit annType)
open Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3 (HeadSyntaxFit)
open Paper16AccessibilityMilestoneStructuralStackCoherentWindowTargetsV3 (lexicalBase)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureTargetsV1 (actualTermMeasure)
open Paper16AccessibilityMilestoneBetaTargetProgramLexicalCoherentFreshTargetsV3 (lexicalFreshWindow)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyTargetsV1 (lexicalInstanceProgram)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1 (typedTermPrograms)
open Paper16AccessibilityMilestoneBetaTargetProgramFreshAssemblyTargetsV2 (FreshRawInstance)

/-- One actual shared source lexical program family, with head callback,
syntax and seed calibration retained, and the complete measured Fresh law.
No coverage, replay, singleton existence or head grammar premise remains. -/
def SelectedLexicalMeasuredFresh : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (TV HV : Program 1),
    ActualTypeGuard TV → HeadSyntaxFit HV →
    ∃ (F Decl DA R : Program 1),
      let s := fixed S K
      let P := typedTermPrograms s F Decl DA R TV HV
      DeclarationTypeFit Decl ∧ AnnotationTypeFit (annType F Decl) ∧
      ActualRawSyntax P.syntaxGuard ∧ IntrinsicWindowCalibrated s (lexicalBase P) ∧
      ∀ fallback : Program 1,
        FreshRawInstance
          (lexicalFreshWindow s F Decl DA R TV HV (namedMeasureBase (actualTermMeasure fallback)))
          (lexicalInstanceProgram F Decl TV HV)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLexicalMeasuredSelectionTargetsV1
