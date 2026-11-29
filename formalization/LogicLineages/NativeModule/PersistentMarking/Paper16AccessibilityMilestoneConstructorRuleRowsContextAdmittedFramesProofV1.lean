module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedFramesTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedWitnessProofV2
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowRawContextFrameBasics
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowRawContextFocusProof
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticAnnotationProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedFramesProofV1

open Spine NumberedWindowSyntax NumberedWindowDomain
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program evaluate)
open List.Vector
open NumberedWindowRawWitnessBits (RawWitness rawBit argsAtBit)
open NumberedWindowArithmeticTermCode (encodeTerm encodeArgs)
open NumberedWindowArithmeticRawWitnessCode (encodeWitness)
open NumberedWindowInternalSparseRawTick (fallbackValue)
open NumberedWindowRawContextAlgorithm (focus context)
open NumberedWindowRawContextFrameView (view)
open NumberedWindowRawContextFrameBasics (showNode nextLiteral)
open NumberedWindowRawContextFocusProof (exactFocus typeEq)
open NumberedWindowArithmeticAnnotationProof (term)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (AnnotationTypeFit)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFramesTargetsV1
  (typedFallbackValue constructorFocusWitness sameFrameType)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedWitnessTargetsV2 (focusedAnnotations)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedWitnessProofV2
  (exact_FocusedAnnotationsOnAcceptedWitness)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedFramesTargetsV1

private theorem argsProject (w : RawWitness) (i : Nat) (qs rs : NArgs)
    (positive : argsAtBit (fun q r => decide (q.type = r.type) && focusedAnnotations w q r) i qs rs = true) :
    argsAtBit (fun q r => decide (q.type = r.type)) i qs rs = true := by
  induction i generalizing qs rs with
  | zero =>
    cases qs <;> cases rs <;> simp only [argsAtBit,Bool.false_eq_true] at positive
    simp only [argsAtBit,Bool.and_eq_true] at positive ⊢
    exact ⟨positive.1.1,positive.2⟩
  | succ i ih =>
    cases qs <;> cases rs <;> simp only [argsAtBit,Bool.false_eq_true] at positive
    simp only [argsAtBit,Bool.and_eq_true] at positive ⊢
    exact ⟨positive.1,ih _ _ positive.2⟩

private theorem filterFocus (Ann : Program 1) (fit : AnnotationTypeFit Ann)
    (w : RawWitness) (i child : Nat) (qs rs : NArgs)
    (positive : argsAtBit (fun q r => decide (q.type = r.type) && focusedAnnotations w q r) i qs rs = true) :
    (((focus i (encodeArgs qs) (encodeArgs rs)).map (fun p => (p.1,child,p.2))).filter
      (sameFrameType Ann)) =
      (focus i (encodeArgs qs) (encodeArgs rs)).map (fun p => (p.1,child,p.2)) := by
  have reports (q r : NTerm) :
      (evaluate Ann (encodeTerm q ::ᵥ nil) == evaluate Ann (encodeTerm r ::ᵥ nil)) =
        decide (q.type = r.type) := by
    rw [fit,fit,term,term]
    exact typeEq q.type r.type
  have yes := (exactFocus i qs rs (fun q r => decide (q.type = r.type))
    (fun q r => evaluate Ann (q ::ᵥ nil) == evaluate Ann (r ::ᵥ nil)) reports).trans
      (argsProject w i qs rs positive)
  cases seen : focus i (encodeArgs qs) (encodeArgs rs) with
  | none => simp [seen]
  | some pair =>
    have equal : (evaluate Ann (pair.1 ::ᵥ nil) == evaluate Ann (pair.2 ::ᵥ nil)) = true := by
      simpa only [seen,Option.any_some] using yes
    simp [seen,Option.filter,sameFrameType,equal]

theorem exact_AdmittedConstructorFramePreservation : AdmittedConstructorFramePreservation := by
  intro S K closed Ann fit w C q r admitted accepted
  have focused := exact_FocusedAnnotationsOnAcceptedWitness S K closed w C q r admitted accepted
  cases w with
  | root w => simp [typedFallbackValue,constructorFocusWitness,encodeWitness,showNode]
  | lam w => simp [typedFallbackValue,constructorFocusWitness,encodeWitness,showNode]
  | auxFunction w => simp [typedFallbackValue,constructorFocusWitness,encodeWitness,showNode]
  | ordinaryBase i w =>
    cases q <;> try (simp only [rawBit,Bool.false_eq_true] at accepted)
    rename_i f qs
    cases r <;> try (simp only [rawBit,Bool.false_eq_true] at accepted)
    rename_i g rs
    change argsAtBit (fun q r => decide (q.type = r.type) && focusedAnnotations w q r) i qs rs = true at focused
    have preserved := filterFocus Ann fit w i (encodeWitness w) qs rs focused
    simp only [typedFallbackValue,constructorFocusWitness,encodeWitness,showNode,if_true,
      fallbackValue,Option.bind_eq_bind,Option.bind_some,nextLiteral,context,view]
    split <;> simp_all only [Option.filter_none]
  | numberedBase i w =>
    cases q <;> try (simp only [rawBit,Bool.false_eq_true] at accepted)
    rename_i f t k qs es
    cases r <;> try (simp only [rawBit,Bool.false_eq_true] at accepted)
    rename_i g u l rs et
    change argsAtBit (fun q r => decide (q.type = r.type) && focusedAnnotations w q r) i qs rs = true at focused
    have preserved := filterFocus Ann fit w i (encodeWitness w) qs rs focused
    simp only [typedFallbackValue,constructorFocusWitness,encodeWitness,showNode,if_true,
      fallbackValue,Option.bind_eq_bind,Option.bind_some,nextLiteral,context,view]
    split <;> simp_all only [Option.filter_none]
  | numberedExtra i w =>
    cases q <;> try (simp only [rawBit,Bool.false_eq_true] at accepted)
    rename_i f t k bs qs
    cases r <;> try (simp only [rawBit,Bool.false_eq_true] at accepted)
    rename_i g u l bt rs
    change argsAtBit (fun q r => decide (q.type = r.type) && focusedAnnotations w q r) i qs rs = true at focused
    have preserved := filterFocus Ann fit w i (encodeWitness w) qs rs focused
    simp only [typedFallbackValue,constructorFocusWitness,encodeWitness,showNode,if_true,
      fallbackValue,Option.bind_eq_bind,Option.bind_some,nextLiteral,context,view]
    split <;> simp_all only [Option.filter_none]

#print axioms exact_AdmittedConstructorFramePreservation

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedFramesProofV1
