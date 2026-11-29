module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedFramesTargetsV1

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedFrameCompilerTargetsV1

open Spine NumberedWindowSyntax NumberedWindowDomain
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program evaluate)
open List.Vector
open NumberedWindowRawWitnessBits (RawWitness rawBit)
open NumberedWindowArithmeticTermCode (encodeTerm)
open NumberedWindowArithmeticRawWitnessCode (encodeWitness)
open NumberedWindowInternalSparseRawTick (fallbackValue)
open NumberedWindowInternalSparseRawFunctionFrame (encodeFrame)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFramesTargetsV1 (typedConstructorFrames)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (AnnotationTypeFit)

/-- The physical typed frame program returns the unchanged original
frame on every actual admitted accepted witness, for all context tags. -/
def AdmittedConstructorFrameCompilation : Prop :=
  ∀ (S : Signature) (K : List Ty), DecisionSourceUniverse.Closed K →
  ∀ (Ann : Program 1), AnnotationTypeFit Ann →
  ∀ (w : RawWitness) (C : BoundContext) (q r : NTerm),
    InWindow S K C q.type q → rawBit S K w q r = true →
    evaluate (typedConstructorFrames Ann)
      (encodeTerm q ::ᵥ encodeWitness w ::ᵥ encodeTerm r ::ᵥ nil) =
      encodeFrame (fallbackValue (encodeTerm q) (encodeWitness w) (encodeTerm r))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedFrameCompilerTargetsV1
