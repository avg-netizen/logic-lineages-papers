module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedRawLoopTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedFramesTargetsV1

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawTraceTargetsV1

open Spine NumberedWindowSyntax NumberedWindowDomain
open NumberedWindowRawContextAlgorithm (RawRoot State tick iterate)
open NumberedWindowRawWitnessBits (RawWitness rawBit)
open NumberedWindowArithmeticTermCode (encodeTerm)
open NumberedWindowArithmeticRawWitnessCode (encodeWitness)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedRawLoopTargetsV1 (typedIterate)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1
  (AnnotationTypeFit)

/-- Each live state carries the current literal witness and its admitted source.
The binder context may grow when the original tick enters a lambda body. -/
inductive AdmittedWitnessState (S : Signature) (K : List Ty) : State → Prop
  | terminal (flag : Bool) : AdmittedWitnessState S K (flag,none)
  | live (flag : Bool) (w : RawWitness) (C : BoundContext) (q r : NTerm) :
    InWindow S K C q.type q → rawBit S K w q r = true →
    AdmittedWitnessState S K (flag,some (encodeTerm q,encodeWitness w,encodeTerm r))

def AdmittedWitnessTrace : Prop :=
  ∀ (S : Signature) (K : List Ty) (root : RawRoot) (s : State),
    AdmittedWitnessState S K s → AdmittedWitnessState S K (tick root s)

def AdmittedRawIteration : Prop :=
  ∀ (S : Signature) (K : List Ty), DecisionSourceUniverse.Closed K →
  ∀ (Ann : Program 1), AnnotationTypeFit Ann →
  ∀ (root : RawRoot) (fuel : Nat) (s : State), AdmittedWitnessState S K s →
    typedIterate Ann root fuel s = iterate root fuel s

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawTraceTargetsV1
