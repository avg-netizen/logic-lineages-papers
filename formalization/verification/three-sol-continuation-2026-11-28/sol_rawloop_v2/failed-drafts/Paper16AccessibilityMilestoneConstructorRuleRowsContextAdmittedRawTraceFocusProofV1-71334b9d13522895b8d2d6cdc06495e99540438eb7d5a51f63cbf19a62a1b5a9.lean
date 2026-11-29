module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawTraceTargetsV1
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowRawContextFocusProof
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowPreservationGuardProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawTraceFocusProofV1

open Spine NumberedWindowSyntax NumberedWindowDomain
open NumberedWindowRawWitnessBits (RawWitness rawBit argsAtBit)
open NumberedWindowRawContextAlgorithm (focus)
open NumberedWindowArithmeticTermCode (encodeTerm encodeArgs)
open NumberedWindowRawContextFocusProof (exactFocus)
open NumberedWindowNumberedDomainProof (ArgsGuard)
open NumberedWindowPreservationGuardProof (annotated consParts)

private theorem locate {S : Signature} {K : List Ty} {C : BoundContext} (w : RawWitness) :
    ∀ (i : Nat) (qs rs : NArgs), ExtrasTyped C qs → ArgsGuard S K qs →
    argsAtBit (rawBit S K w) i qs rs = true →
      ∃ q r : NTerm, InWindow S K C q.type q ∧ rawBit S K w q r = true ∧
        argsAtBit (fun a b => decide ((encodeTerm a,encodeTerm b) = (encodeTerm q,encodeTerm r)))
          i qs rs = true := by
  intro i
  induction i with
  | zero =>
    intro qs rs typed guard yes
    cases typed with
    | nil => cases rs <;> simp [argsAtBit] at yes
    | cons head rest =>
      cases rs with
      | nil => simp [argsAtBit] at yes
      | cons r rs =>
        simp only [argsAtBit,Bool.and_eq_true] at yes
        refine ⟨_,r,annotated ⟨head,(consParts guard).1⟩,yes.1,?_⟩
        simp only [argsAtBit,decide_true,Bool.true_and,yes.2]
  | succ i ih =>
    intro qs rs typed guard yes
    cases typed with
    | nil => cases rs <;> simp [argsAtBit] at yes
    | cons head rest =>
      cases rs with
      | nil => simp [argsAtBit] at yes
      | cons r rs =>
        simp only [argsAtBit,Bool.and_eq_true] at yes
        obtain ⟨q,r',admitted,accepted,seen⟩ := ih _ rs rest (consParts guard).2 yes.2
        exact ⟨q,r',admitted,accepted,by simpa only [argsAtBit,Bool.and_eq_true] using
          And.intro yes.1 seen⟩

theorem admittedFocus {S : Signature} {K : List Ty} {C : BoundContext}
    (w : RawWitness) (i : Nat) (qs rs : NArgs)
    (typed : ExtrasTyped C qs) (guard : ArgsGuard S K qs)
    (yes : argsAtBit (rawBit S K w) i qs rs = true) :
    ∃ q r : NTerm, InWindow S K C q.type q ∧ rawBit S K w q r = true ∧
      focus i (encodeArgs qs) (encodeArgs rs) = some (encodeTerm q,encodeTerm r) := by
  obtain ⟨q,r,admitted,accepted,found⟩ := locate w i qs rs typed guard yes
  have chosen :=
    (exactFocus i qs rs
      (fun a b => decide ((encodeTerm a,encodeTerm b) = (encodeTerm q,encodeTerm r)))
      (fun a b => decide ((a,b) = (encodeTerm q,encodeTerm r))) (fun _ _ => rfl)).trans found
  refine ⟨q,r,admitted,accepted,?_⟩
  cases seen : focus i (encodeArgs qs) (encodeArgs rs) with
  | none => simp [seen,Option.any] at chosen
  | some pair =>
    have same : pair = (encodeTerm q,encodeTerm r) := by
      simpa only [seen,Option.any_some,decide_eq_true_eq] using chosen
    exact congrArg some same

#print axioms admittedFocus
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawTraceFocusProofV1
