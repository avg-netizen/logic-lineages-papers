module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeObservedAttachTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScalarEdgeTargets

/-! Numerical calibration of the structural exchange using the same lexical
annotation, type and head syntax programs available on the constructor tuple. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeCalibrationTargetsV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparseAddressPositiveCalibrationTargets (ActualTypeGuard)
open NumberedWindowInternalSparseScalarEdgeTargets (ActualTermExchange)
open NumberedWindowScalarAlgorithm (Settings)
open Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3 (HeadSyntaxFit)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (AnnotationTypeFit DeclarationTypeFit annType)
open Paper16AccessibilityMilestoneStructuralStackExchangeInductionTargetsV1 (ExchangeImagePrograms)
open Paper16AccessibilityMilestoneStructuralStackExchangeMemoTargetsV2 (literalHeadExchange)
open Paper16AccessibilityMilestoneStructuralStackExchangeObservedAttachTargetsV1 (structuralExchangeProgram)

def lexicalExchangePrograms (s : Settings) (F Decl TV HV : Program 1) (bound : Program 3) : ExchangeImagePrograms :=
  ⟨literalHeadExchange s.equivalentHeads,Decl,bound,annType F Decl,TV,HV⟩

def LexicalStructuralExchangeCalibrated : Prop :=
  ∀ (s : Settings) (F Decl TV HV : Program 1) (bound : Program 3),
    ActualTypeGuard TV → HeadSyntaxFit HV → DeclarationTypeFit Decl → AnnotationTypeFit (annType F Decl) →
    ActualTermExchange s (structuralExchangeProgram (lexicalExchangePrograms s F Decl TV HV bound))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeCalibrationTargetsV1
