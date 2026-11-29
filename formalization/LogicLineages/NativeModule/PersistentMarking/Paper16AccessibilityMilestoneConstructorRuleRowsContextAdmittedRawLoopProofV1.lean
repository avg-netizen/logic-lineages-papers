module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawTraceTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.NumberedWindowRawContextTargets
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawTraceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedFramesProofV1
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowRawContextChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticRawWitnessCodeChecks

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawLoopProofV1

open Spine NumberedWindowSyntax NumberedWindowDomain
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowFieldAlgorithm (unpackNode)
open NumberedWindowRawContextAlgorithm (RawRoot State tick iterate run)
open NumberedWindowRawContextTargets (RootCalibration)
open NumberedWindowRawContextChecks (exact_WitnessFuel)
open NumberedWindowRawWitnessBits (RawWitness rawBit)
open NumberedWindowArithmeticTermCode (encodeTerm)
open NumberedWindowArithmeticRawWitnessCode (encodeWitness decodeWitnessFuel)
open NumberedWindowArithmeticRawWitnessCodeChecks (exact_RawWitnessFuelCalibration)
open NumberedWindowInternalSparseRawTick (fallbackValue)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (AnnotationTypeFit)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFramesTargetsV1
  (constructorFocusWitness typedFallbackValue sameFrameType)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedRawLoopTargetsV1 (typedTick typedIterate typedRun)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedFramesProofV1 (exact_AdmittedConstructorFramePreservation)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawTraceTargetsV1
open Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawTraceProofV1 (exact_AdmittedWitnessTrace)

private theorem focusedTick (root : RawRoot) (b : Bool) (q w r : Nat)
    (guard : constructorFocusWitness w = true) :
    tick root (b,some (q,w,r)) = (false,fallbackValue q w r) := by
  cases decoded : unpackNode w with
  | none => simp [constructorFocusWitness,decoded] at guard
  | some node =>
    rcases node with ⟨_ | t, fields⟩
    · simp [constructorFocusWitness,decoded] at guard
    · simp [tick,fallbackValue,decoded]

private theorem typedTickOfFallback (Ann : Program 1) (root : RawRoot) (b : Bool) (q w r : Nat)
    (unchanged : typedFallbackValue Ann q w r = fallbackValue q w r) :
    typedTick Ann root (b,some (q,w,r)) = tick root (b,some (q,w,r)) := by
  cases guard : constructorFocusWitness w with
  | false => simp [typedTick,guard]
  | true =>
    simp only [typedFallbackValue,guard,if_true] at unchanged
    simp only [typedTick,guard,if_true,focusedTick root b q w r guard,unchanged]

private theorem tickAgreesOrRejects (Ann : Program 1) (root : RawRoot) (s : State) :
    typedTick Ann root s = tick root s ∨ typedTick Ann root s = (false,none) := by
  rcases s with ⟨b,_ | ⟨q,w,r⟩⟩
  · exact Or.inl rfl
  · cases guard : constructorFocusWitness w with
    | false => exact Or.inl (by simp [typedTick,guard])
    | true =>
      simp only [typedTick,guard,if_true,focusedTick root b q w r guard]
      cases old : fallbackValue q w r with
      | none => exact Or.inl rfl
      | some frame =>
        cases ok : sameFrameType Ann frame with
        | false => exact Or.inr (by simp [Option.filter,ok])
        | true => exact Or.inl (by simp [Option.filter,ok])

private theorem typedTerminal (Ann : Program 1) (root : RawRoot) (fuel : Nat) (b : Bool) :
    typedIterate Ann root fuel (b,none) = (b,none) := by
  induction fuel with
  | zero => rfl
  | succ k ih => exact ih

/-- The filter only declines contextual frames. Any successful filtered
execution is already a successful execution of the source checker. -/
theorem exact_TypedRawLoopSound (Ann : Program 1) (root : RawRoot) (fuel : Nat) (s : State) :
    (typedIterate Ann root fuel s).1 = true → (iterate root fuel s).1 = true := by
  induction fuel generalizing s with
  | zero => exact id
  | succ k ih =>
    intro yes
    rcases tickAgreesOrRejects Ann root s with same | rejected
    · exact ih (tick root s) (by simpa only [typedIterate,same] using yes)
    · simp only [typedIterate,rejected,typedTerminal,Bool.false_eq_true] at yes

theorem exact_AdmittedRawIteration : AdmittedRawIteration := by
  intro S K closed Ann fit root fuel
  induction fuel with
  | zero => intro s hs; rfl
  | succ k ih =>
    intro s hs
    have unchanged : typedTick Ann root s = tick root s := by
      cases hs with
      | terminal b => rfl
      | live b w C q r admitted yes =>
        exact typedTickOfFallback Ann root b _ _ _
          (exact_AdmittedConstructorFramePreservation S K closed Ann fit w C q r admitted yes)
    simp only [typedIterate,iterate,unchanged]
    exact ih _ (exact_AdmittedWitnessTrace S K root s hs)

/-- Use the original bounded decoder at the same numeric fuel and code.
Admission of the literal source suffices once the original run accepts. -/
theorem exact_AdmittedBoundedRawRun (S : Signature) (K : List Ty)
    (closed : DecisionSourceUniverse.Closed K) (Ann : Program 1) (fit : AnnotationTypeFit Ann)
    (root : RawRoot) (rootFit : RootCalibration S K root) (fuel w : Nat)
    (C : BoundContext) (q r : NTerm) (source : InWindow S K C q.type q) :
    typedRun Ann root fuel (encodeTerm q) w (encodeTerm r) =
      run root fuel (encodeTerm q) w (encodeTerm r) := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · exact exact_TypedRawLoopSound Ann root fuel _
  · intro original
    have accepted :=
      (exact_WitnessFuel S K root rootFit fuel w q r).symm.trans original
    cases parsed : decodeWitnessFuel fuel w with
    | none => simp only [parsed,Option.any_none,Bool.false_eq_true] at accepted
    | some witness =>
      have yes : rawBit S K witness q r = true := by
        simpa only [parsed,Option.any_some] using accepted
      have code := exact_RawWitnessFuelCalibration.1 fuel w witness parsed
      have trace := exact_AdmittedRawIteration S K closed Ann fit root fuel _
        (AdmittedWitnessState.live false witness C q r source yes)
      have result : typedRun Ann root fuel (encodeTerm q) (encodeWitness witness) (encodeTerm r) =
          run root fuel (encodeTerm q) (encodeWitness witness) (encodeTerm r) :=
        congrArg Prod.fst trace
      rw [code] at result
      exact result.trans original

#print axioms exact_TypedRawLoopSound
#print axioms exact_AdmittedRawIteration
#print axioms exact_AdmittedBoundedRawRun
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawLoopProofV1
