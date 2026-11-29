module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedWitnessTargetsV2
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowRawWitnessContextSound
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowPreservationRawProof
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowTypingBitsChecks

/-! Frozen target SHA-256 `23a80010e87fc8192c91f12b594bcab0fe13e73fdfacf23056aadd9adf4eb03b`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedWitnessProofV2

open Spine NumberedWindowSyntax NumberedWindowDomain
open NumberedWindowRawWitnessBits (RawWitness rawBit argsAtBit finiteWindowWitnessBit)
open NumberedWindowNumberedDomainProof (ArgsGuard)
open NumberedWindowPreservationGuardProof (annotated ordinaryParts appParts lamBody consParts toExtras)
open NumberedWindowPreservationRawProof (rawGuard)
open NumberedWindowTypingBitsChecks (exact_FiniteWindowBit)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedWitnessTargetsV2

private theorem focusedArgs {S : Signature} {K : List Ty} (closed : DecisionSourceUniverse.Closed K)
    (w : RawWitness) (C : BoundContext)
    (preserves : ∀ (q r : NTerm), InWindow S K C q.type q →
      rawBit S K w q r = true → focusedAnnotations w q r = true) :
    ∀ (i : Nat) (source target : NArgs),
      ExtrasTyped C source → ArgsGuard S K source →
      argsAtBit (rawBit S K w) i source target = true →
      argsAtBit (fun q r => decide (q.type = r.type) && focusedAnnotations w q r)
        i source target = true := by
  intro i
  induction i with
  | zero =>
    intro source target typed guard positive
    cases typed with
    | nil => cases target <;> simp [argsAtBit] at positive
    | cons typed rest =>
      cases target with
      | nil => simp [argsAtBit] at positive
      | cons r rs =>
        simp only [argsAtBit,Bool.and_eq_true] at positive ⊢
        have child := annotated ⟨typed,(consParts guard).1⟩
        have step := NumberedWindowRawWitnessContextSound.term S K w _ r positive.1
        have h := (rawGuard closed step C child).1
        exact ⟨⟨decide_eq_true h.symm,preserves _ r child positive.1⟩,positive.2⟩
  | succ i ih =>
    intro source target typed guard positive
    cases typed with
    | nil => cases target <;> simp [argsAtBit] at positive
    | cons typed rest =>
      cases target with
      | nil => simp [argsAtBit] at positive
      | cons r rs =>
        simp only [argsAtBit,Bool.and_eq_true] at positive ⊢
        exact ⟨positive.1,ih _ rs rest (consParts guard).2 positive.2⟩

theorem exact_FocusedAnnotationsOnAcceptedWitness : FocusedAnnotationsOnAcceptedWitness := by
  intro S K closed w
  induction w with
  | root => intro C q r typed accepted; rfl
  | lam w ih =>
    intro C q r typed accepted
    cases q <;> try (simp only [rawBit,Bool.false_eq_true] at accepted)
    case lam σ q =>
      cases r <;> try (simp only [rawBit,Bool.false_eq_true] at accepted)
      case lam ρ r =>
        simp only [rawBit,Bool.and_eq_true] at accepted
        exact ih (C.push σ) q r (lamBody typed) accepted.2
  | ordinaryBase i w ih =>
    intro C q r typed accepted
    cases q <;> try (simp only [rawBit,Bool.false_eq_true] at accepted)
    case ordinary f source =>
      cases r <;> try (simp only [rawBit,Bool.false_eq_true] at accepted)
      case ordinary g target =>
        simp only [rawBit,Bool.and_eq_true] at accepted
        obtain ⟨base,_,guard⟩ := ordinaryParts typed
        exact focusedArgs closed w C (ih C) i source target (toExtras base) guard accepted.2
  | numberedBase i w ih =>
    intro C q r typed accepted
    cases q <;> try (simp only [rawBit,Bool.false_eq_true] at accepted)
    case numbered f τ k source extras =>
      cases r <;> try (simp only [rawBit,Bool.false_eq_true] at accepted)
      case numbered g ρ l target others =>
        simp only [rawBit,Bool.and_eq_true] at accepted
        obtain ⟨base,_,_,guard,_⟩ := NumberedWindowNumberedDomainProof.parts typed
        exact focusedArgs closed w C (ih C) i source target (toExtras base) guard accepted.2
  | numberedExtra i w ih =>
    intro C q r typed accepted
    cases q <;> try (simp only [rawBit,Bool.false_eq_true] at accepted)
    case numbered f τ k base source =>
      cases r <;> try (simp only [rawBit,Bool.false_eq_true] at accepted)
      case numbered g ρ l other target =>
        simp only [rawBit,Bool.and_eq_true] at accepted
        obtain ⟨_,extras,_,_,guard⟩ := NumberedWindowNumberedDomainProof.parts typed
        exact focusedArgs closed w C (ih C) i source target extras guard accepted.2
  | auxFunction w ih =>
    intro C q r typed accepted
    cases q <;> try (simp only [rawBit,Bool.false_eq_true] at accepted)
    case auxApp σ τ q a =>
      cases r <;> try (simp only [rawBit,Bool.false_eq_true] at accepted)
      case auxApp ρ υ r b =>
        simp only [rawBit,Bool.and_eq_true] at accepted
        exact ih C q r (annotated (appParts typed).1) accepted.2

theorem exact_FocusedAnnotationsOnWindowWitness : FocusedAnnotationsOnWindowWitness := by
  intro S K closed w Γ τ q r
  cases result : finiteWindowWitnessBit S K Γ τ w q r with
  | false => rfl
  | true =>
    simp only [finiteWindowWitnessBit,Bool.and_eq_true] at result
    have source := (exact_FiniteWindowBit S K Γ τ q).mp result.1.2
    have checks := exact_FocusedAnnotationsOnAcceptedWitness S K closed w _ q r
      (annotated source) result.1.1
    simp only [checks, Bool.and_self]

#print axioms exact_FocusedAnnotationsOnAcceptedWitness
#print axioms exact_FocusedAnnotationsOnWindowWitness
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedWitnessProofV2
