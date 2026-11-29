module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRawRequirementsTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSeedSelectionTargetsV3

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalAuxWindowMemoTargets (IntrinsicWindowCalibrated)
open NumberedWindowInternalSparseTypedRawTargets (ActualRawSyntax)
open NumberedWindowInternalSparseAddressPositiveCalibrationTargets (ActualTypeGuard)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (annType annArgs AnnotationTypeFit DeclarationTypeFit)
open Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3
  (structuralSyntax structuralAdmission HeadSyntaxFit)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicTargetsV1
  (lexicalIntrinsicBase AnnotationFit AdmissionFit RawRequirementsFit)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRawRequirementsTargetsV1
  (ArgumentAnnotationFit DeclarationArgumentFit selectedTermRequirements selectedArgsRequirements ArgsRequirementsFit)

def SelectedLexicalIntrinsicSeed : Prop :=
  ∀ (s : Settings) (TV HV : Program 1),
    ActualTypeGuard TV → HeadSyntaxFit HV →
    ∃ F D DA R : Program 1,
      let Ann := annType F D
      let AnnArgs := annArgs F D
      let V₀ := structuralSyntax Ann TV HV
      let Adm := structuralAdmission s Ann TV HV
      let Req := selectedTermRequirements R Ann AnnArgs DA
      let ArgsReq := selectedArgsRequirements R Ann AnnArgs DA
      let seed := lexicalIntrinsicBase V₀ Ann Adm Req
      AnnotationTypeFit F ∧ DeclarationTypeFit D ∧
      AnnotationFit Ann ∧ ArgumentAnnotationFit AnnArgs ∧ DeclarationArgumentFit DA ∧
      ActualRawSyntax V₀ ∧ AdmissionFit s Adm ∧ RawRequirementsFit Req ∧ ArgsRequirementsFit ArgsReq ∧
      IntrinsicWindowCalibrated s seed

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSeedSelectionTargetsV3
