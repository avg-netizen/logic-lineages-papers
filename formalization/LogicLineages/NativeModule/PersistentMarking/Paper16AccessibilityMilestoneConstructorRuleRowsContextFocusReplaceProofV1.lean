module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusReplaceTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserNumericChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserRawPairProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusReplaceProofV1

open NumberedWindowFieldAlgorithm (unpack)
open NumberedWindowInternalSparseFieldParserNumericChecks (exact_OriginalUnpackCases)
open NumberedWindowInternalSparseFieldParserRawPairProof (decodedPair)
open NumberedWindowPairAlgorithm (pair decode)
open NumberedWindowRawContextAlgorithm (cell focus skipPrefix skipPair)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusReplaceTargetsV1

private theorem unpackCell (q h tail : Nat) (parts : cell q = some (h,tail)) :
    unpack q = (unpack tail).map (fun xs => h :: xs) := by
  cases q with
  | zero => simp [cell] at parts
  | succ n =>
    change decode n = some (h,tail) at parts
    have code := decodedPair parts
    rw [← code]
    exact exact_OriginalUnpackCases.2.2 h tail

private theorem unfoldList (q h t : Nat) (part : cell q = some (h,t))
    (xs : List Nat) (list : unpack q = some xs) :
    ∃ tail, unpack t = some tail ∧ xs = h :: tail := by
  rw [unpackCell q h t part] at list
  cases decoded : unpack t with
  | none => simp [decoded] at list
  | some tail =>
    have eq : h :: tail = xs := by simpa [decoded] using list
    exact ⟨tail,rfl,eq.symm⟩

private theorem absent (i : Nat) : skipPrefix i none = none := by
  induction i with
  | zero => rfl
  | succ i ih => exact ih

theorem exact_ContextFocusReplace : ContextFocusReplace := by
  intro i
  induction i with
  | zero =>
    intro q r a b qs rs src dst selected
    cases left : cell q with
    | none => simp [focus,skipPrefix,Option.bind_eq_bind,left] at selected
    | some hp =>
      obtain ⟨h,t⟩ := hp
      cases right : cell r with
      | none => simp [focus,skipPrefix,Option.bind_eq_bind,left,right] at selected
      | some kp =>
        obtain ⟨k,u⟩ := kp
        by_cases same : t = u
        · have heads : h = a ∧ k = b := by
            simpa [focus,skipPrefix,Option.bind_eq_bind,left,right,same] using selected
          obtain ⟨eqA,eqB⟩ := heads
          subst a
          subst b
          obtain ⟨tail,tailRead,sourceShape⟩ := unfoldList q h t left qs src
          obtain ⟨other,otherRead,targetShape⟩ := unfoldList r k u right rs dst
          rw [← same] at otherRead
          have tails := Option.some.inj (tailRead.symm.trans otherRead)
          exact ⟨[],tail,rfl,sourceShape,by simpa only [List.nil_append,← tails] using targetShape⟩
        · simp [focus,skipPrefix,Option.bind_eq_bind,left,right,same] at selected
  | succ i ih =>
    intro q r a b qs rs src dst selected
    cases left : cell q with
    | none => simp [focus,skipPrefix,Option.bind_eq_bind,skipPair,left,absent] at selected
    | some hp =>
      obtain ⟨h,t⟩ := hp
      cases right : cell r with
      | none => simp [focus,skipPrefix,Option.bind_eq_bind,skipPair,left,right,absent] at selected
      | some kp =>
        obtain ⟨k,u⟩ := kp
        by_cases same : h = k
        · have deeper : focus i t u = some (a,b) := by
            simpa only [focus,skipPrefix,Option.bind_eq_bind,skipPair,Option.bind_some,left,right,beq_iff_eq,same,if_true] using selected
          obtain ⟨tl,tlRead,sourceShape⟩ := unfoldList q h t left qs src
          obtain ⟨tr,trRead,targetShape⟩ := unfoldList r k u right rs dst
          obtain ⟨pre,tail,depth,srcAfter,dstAfter⟩ := ih t u a b tl tr tlRead trRead deeper
          exact ⟨h :: pre,tail,congrArg Nat.succ depth,
            by simp only [sourceShape,srcAfter,List.cons_append],by simp only [targetShape,← same,dstAfter,List.cons_append]⟩
        · simp [focus,skipPrefix,Option.bind_eq_bind,skipPair,left,right,same,absent] at selected

#print axioms exact_ContextFocusReplace

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusReplaceProofV1
