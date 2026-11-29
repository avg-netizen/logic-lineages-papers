module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedRawLoopTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedFramesTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticScalarTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseTypedRawTargets

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawWindowTargetsV1

open Spine NumberedWindowSyntax NumberedWindowDomain
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowRawContextAlgorithm (run)
open NumberedWindowConcreteCheckers (root)
open NumberedWindowScalarAlgorithm (admitted)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowArithmeticTyCode (decodeTy)
open NumberedWindowArithmeticTermCode (encodeTerm)
open NumberedWindowInternalSparseRawTickTargets (ActualRoot)
open NumberedWindowInternalSparsePathAdvanceTargets (ActualRawCalibration)
open NumberedWindowInternalSparseTypedRawTargets (ActualRawSyntax ActualPackedWindow)
open NumberedWindowInternalSparseTypedRaw (typedRaw5)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (AnnotationTypeFit)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFramesTargetsV1 (typedConstructorFrames)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedRawLoopTargetsV1 (typedRun TypedFallbackCalibration)

/-- Decode individual required slots. Unused non-type entries in the
numeric context do not affect the original lexical check. -/
def decodedBoundContext (ctx : List Nat) : BoundContext :=
  fun i => (ctx[i]?).bind decodeTy

def FixedSourceAdmission : Prop := ∀ (S : Signature) (K : List Ty) (ctx : List Nat) (ty q : Nat),
  admitted (fixed S K) ctx ty q = true →
    ∃ Q : NTerm, encodeTerm Q = q ∧ InWindow S K (decodedBoundContext ctx) Q.type Q

def AdmittedRaw5Calibration : Prop :=
  ∀ (S : Signature) (K : List Ty), DecisionSourceUniverse.Closed K →
  ∀ (Ann : Program 1), AnnotationTypeFit Ann →
  ∀ (p other W : Program 3) (V : Program 1),
    ActualRoot (root S.entries (fixed S K)) p → TypedFallbackCalibration Ann other →
    ActualRawSyntax V → ActualPackedWindow (fixed S K) W →
    ActualRawCalibration S.entries (fixed S K) (typedRaw5 p other W V)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawWindowTargetsV1
