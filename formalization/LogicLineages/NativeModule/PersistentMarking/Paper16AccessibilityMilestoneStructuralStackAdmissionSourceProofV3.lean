module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmissionSourceTargetsV3
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAuxGuardNumericProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserRawPairProof

/-! Factor the original two recursive sources at the same raw children.
Frozen target SHA-256 `69b55fbce5d00e3686b5892c3da164002b608bcbd8c640d858c17c0d31c05096`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmissionSourceProofV3

open NumberedWindowInternalLiteralAuxGuardNumericProof (fieldBelow previous)
open NumberedWindowInternalSparseFieldParserRawPairProof (decodedPair)
open NumberedWindowPairAlgorithm (pair decode)
open NumberedWindowFieldAlgorithm (unpackNode)
open Paper16AccessibilityMilestoneStructuralStackAdmissionSourceTargetsV3

private abbrev Window := NumberedWindowAdmissionAlgorithm.Window

private theorem earlierSyntax {n q : Nat} (small : q < n) :
    (NumberedWindowSyntaxAlgorithm.table n).getD q (false,false) =
      NumberedWindowSyntaxAlgorithm.syntaxBits q := by
  rw [List.getD_eq_getElem?_getD,
    previous NumberedWindowSyntaxAlgorithm.table NumberedWindowSyntaxAlgorithm.syntaxBits
      rfl (fun _ => rfl) small] <;> rfl

private theorem earlierAdmission (w : Window) {n q : Nat} (small : q < n) :
    (NumberedWindowAdmissionAlgorithm.table w n).getD q (false,false) =
      NumberedWindowAdmissionAlgorithm.rawBits w q := by
  rw [List.getD_eq_getElem?_getD,
    previous (NumberedWindowAdmissionAlgorithm.table w) (NumberedWindowAdmissionAlgorithm.rawBits w)
      rfl (fun _ => rfl) small] <;> rfl

private theorem pureTerm (raw : Nat) :
    (guardColumns none raw).1 = expectedGuardTerm none raw := by
  change NumberedWindowSyntaxAlgorithm.termNext raw (NumberedWindowSyntaxAlgorithm.table raw) = _
  cases seen : unpackNode raw with
  | none =>
    simp [NumberedWindowSyntaxAlgorithm.termNext,expectedGuardTerm,seen]
  | some entry =>
    obtain ⟨tag,fields⟩ := entry
    have child (q : Nat) (h : q ∈ fields) :
        ((NumberedWindowSyntaxAlgorithm.table raw)[q]?).getD (false,false) =
          NumberedWindowSyntaxAlgorithm.syntaxBits q := by
      simpa only [List.getD_eq_getElem?_getD] using earlierSyntax (fieldBelow seen h)
    rcases tag with _ | _ | _ | _ | _ | _ | _ | tag
    all_goals rcases fields with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,_ | ⟨e,_ | ⟨f,rest⟩⟩⟩⟩⟩⟩
    all_goals simp [guardColumns,NumberedWindowSyntaxAlgorithm.termNext,NumberedWindowSyntaxAlgorithm.termParts,
      expectedGuardTerm,guardStoredType,guardStoredHead,guardArrow,seen,child]
    all_goals simp only [Bool.and_assoc]

private theorem admittedTerm (w : Window) (raw : Nat) :
    (guardColumns (some w) raw).1 = expectedGuardTerm (some w) raw := by
  change (NumberedWindowSyntaxAlgorithm.termNext raw (NumberedWindowSyntaxAlgorithm.table raw) &&
    NumberedWindowAdmissionAlgorithm.termNext w raw (NumberedWindowAdmissionAlgorithm.table w raw)) = _
  cases seen : unpackNode raw with
  | none =>
    simp [NumberedWindowSyntaxAlgorithm.termNext,expectedGuardTerm,seen]
  | some entry =>
    obtain ⟨tag,fields⟩ := entry
    have syntaxChild (q : Nat) (h : q ∈ fields) :
        ((NumberedWindowSyntaxAlgorithm.table raw)[q]?).getD (false,false) =
          NumberedWindowSyntaxAlgorithm.syntaxBits q := by
      simpa only [List.getD_eq_getElem?_getD] using earlierSyntax (fieldBelow seen h)
    have admissionChild (q : Nat) (h : q ∈ fields) :
        ((NumberedWindowAdmissionAlgorithm.table w raw)[q]?).getD (false,false) =
          NumberedWindowAdmissionAlgorithm.rawBits w q := by
      simpa only [List.getD_eq_getElem?_getD] using earlierAdmission w (fieldBelow seen h)
    rcases tag with _ | _ | _ | _ | _ | _ | _ | tag
    all_goals rcases fields with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,_ | ⟨e,_ | ⟨f,rest⟩⟩⟩⟩⟩⟩
    all_goals simp only [NumberedWindowSyntaxAlgorithm.termNext, NumberedWindowAdmissionAlgorithm.termNext,
      expectedGuardTerm, seen, Option.any_some, Prod.fst, Prod.snd]
    all_goals first
      | rfl
      | simp [NumberedWindowSyntaxAlgorithm.termParts, NumberedWindowAdmissionAlgorithm.termParts,
          guardStoredType, guardStoredHead, guardArrow, syntaxChild, admissionChild,
          guardColumns, NumberedWindowAdmissionAlgorithm.bits]
    all_goals simp only [Bool.and_assoc,Bool.and_comm,Bool.and_left_comm]

private theorem cellBounds {i a b : Nat} (found : decode i = some (a,b)) :
    a < i+1 ∧ b < i+1 := by
  have code := decodedPair found
  let s := a+b
  have hs : s ≤ s*s := by
    by_cases z : s = 0
    · rw [z]
    · have one : 1 ≤ s := Nat.pos_of_ne_zero z
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left s one
  have p : s ≤ pair a b := Nat.le_trans hs (Nat.le_add_right (s*s) a)
  rw [← code]
  exact ⟨Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right a b) p),
    Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_left b a) p)⟩

private theorem argumentColumn (window : Option Window) (raw : Nat) :
    (guardColumns window raw).2 = expectedGuardArgs window raw := by
  cases raw with
  | zero => cases window <;> rfl
  | succ i =>
    cases cell : decode i with
    | none =>
      cases window <;>
        simp [guardColumns,NumberedWindowSyntaxAlgorithm.syntaxBits,NumberedWindowSyntaxAlgorithm.argsNext,
          NumberedWindowAdmissionAlgorithm.bits,NumberedWindowAdmissionAlgorithm.rawBits,
          NumberedWindowAdmissionAlgorithm.argsNext,expectedGuardArgs,cell]
    | some entry =>
      obtain ⟨a,b⟩ := entry
      obtain ⟨h,t⟩ := cellBounds cell
      cases window with
      | none =>
        change NumberedWindowSyntaxAlgorithm.argsNext (i+1) (NumberedWindowSyntaxAlgorithm.table (i+1)) = _
        simp only [NumberedWindowSyntaxAlgorithm.argsNext,expectedGuardArgs,cell,Option.any_some,
          earlierSyntax h,earlierSyntax t,guardColumns]
      | some w =>
        change (NumberedWindowSyntaxAlgorithm.argsNext (i+1) (NumberedWindowSyntaxAlgorithm.table (i+1)) &&
          NumberedWindowAdmissionAlgorithm.argsNext (i+1) (NumberedWindowAdmissionAlgorithm.table w (i+1))) = _
        simp only [NumberedWindowSyntaxAlgorithm.argsNext,NumberedWindowAdmissionAlgorithm.argsNext,
          expectedGuardArgs,cell,Option.any_some,earlierSyntax h,earlierSyntax t,earlierAdmission w h,
          earlierAdmission w t,guardColumns,NumberedWindowAdmissionAlgorithm.bits,
          Bool.and_comm,Bool.and_assoc,Bool.and_left_comm]

theorem exact_GuardSourceRecurrence : GuardSourceRecurrence := by
  intro window raw
  apply Prod.ext
  · cases window with
    | none => exact pureTerm raw
    | some w => exact admittedTerm w raw
  · exact argumentColumn window raw

#print axioms exact_GuardSourceRecurrence

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmissionSourceProofV3
