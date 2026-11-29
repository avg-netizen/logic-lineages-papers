module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedWitnessTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFramesTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticRawWitnessCode

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedFramesTargetsV1

open Spine NumberedWindowSyntax NumberedWindowDomain
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowRawWitnessBits (RawWitness rawBit)
open NumberedWindowArithmeticTermCode (encodeTerm)
open NumberedWindowArithmeticRawWitnessCode (encodeWitness)
open NumberedWindowInternalSparseRawTick (fallbackValue)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFramesTargetsV1 (typedFallbackValue)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (AnnotationTypeFit)

/-- The actual numeric typed frame preserves the original contextual
frame at every admitted accepted source witness, including all constructor
positions. No equality of untyped raw relations is claimed. -/
def AdmittedConstructorFramePreservation : Prop :=
  ∀ (S : Signature) (K : List Ty), DecisionSourceUniverse.Closed K →
  ∀ (Ann : Program 1), AnnotationTypeFit Ann →
  ∀ (w : RawWitness) (C : BoundContext) (q r : NTerm),
    InWindow S K C q.type q → rawBit S K w q r = true →
    typedFallbackValue Ann (encodeTerm q) (encodeWitness w) (encodeTerm r) =
      fallbackValue (encodeTerm q) (encodeWitness w) (encodeTerm r)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedFramesTargetsV1
