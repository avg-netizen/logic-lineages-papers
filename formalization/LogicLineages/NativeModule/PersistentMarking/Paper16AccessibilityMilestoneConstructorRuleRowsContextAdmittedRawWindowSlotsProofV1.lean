module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawWindowTargetsV1
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticLexicalChecks

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawWindowSlotsProofV1

open Spine NumberedWindowLexicalAlgorithm NumberedWindowArithmeticLexicalTargets
open NumberedWindowSyntax NumberedWindowTypingBits NumberedWindowArithmeticTyCode NumberedWindowArithmeticTermCode
open NumberedWindowArithmeticFields NumberedWindowArithmeticNodeProof NumberedWindowArithmeticCodecLaws
open NumberedWindowArithmeticPair (pair)
open NumberedWindowArithmeticAtomCodeChecks (exact_TyCodec)
open NumberedWindowArithmeticLexicalChecks (exact_LiteralLexicalRequirements)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawWindowTargetsV1 (decodedBoundContext)

private theorem tableLength (n : Nat) : (table n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [table,ih]

private theorem earlier {n i : Nat} (hi : i < n) : (table n)[i]? = some (requirements i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : i < n
    · simp only [table,List.getElem?_append_left (tableLength n ▸ h)]
      exact ih h
    · have he : i = n := by omega
      subst i
      change (table n ++ [requirements n])[n]? = some (requirements n)
      simpa only [tableLength] using (List.getElem?_concat_length (l := table n) (a := requirements n))

private theorem nodeTerm (tag : Nat) (fs : List Nat) :
    (requirements (encodeNode tag fs)).1 = termParts (table (encodeNode tag fs)) tag fs := by
  change NumberedWindowLexicalAlgorithm.termNext _ _ = _
  simp [NumberedWindowLexicalAlgorithm.termNext,← NumberedWindowArithmeticFieldAlgorithmChecks.exact_ExactTaggedNodeCodec.2,nodeRound]

private theorem child (tag : Nat) (fs : List Nat) (x : Nat) (hx : x ∈ fs) :
    (table (encodeNode tag fs))[x]? = some (requirements x) := earlier (nodeBelow tag fs x hx)

private theorem childValue (tag : Nat) (fs : List Nat) (x : Nat) (hx : x ∈ fs) :
    (table (encodeNode tag fs)).getD x default = requirements x := by
  rw [List.getD_eq_getElem?_getD,child tag fs x hx,Option.getD_some]

private theorem argsCell (q r : Nat) : (requirements (pair q r + 1)).2 =
    join (requirements q).1 (requirements r).2 := by
  have l := earlier (Nat.lt_succ_of_le (pairBounds q r).1)
  have h := earlier (Nat.lt_succ_of_le (pairBounds q r).2)
  change NumberedWindowLexicalAlgorithm.argsNext (pair q r + 1) (table (pair q r + 1)) = _
  simp [NumberedWindowLexicalAlgorithm.argsNext,← NumberedWindowActualPairAlgorithmChecks.currentDecoder,
    pairRound,List.getD_eq_getElem?_getD,l,h]

private def TypeSlots (r : Requirement) : Prop :=
  ∀ i n, (i,n) ∈ r.2 → ∃ σ, encodeTy σ = n

private theorem emptySlots : TypeSlots empty := by
  intro i n h
  cases h

private theorem slotType (i : Nat) (σ : Ty) : TypeSlots (slot i (encodeTy σ)) := by
  intro j n h
  change (j,n) ∈ [(i,encodeTy σ)] at h
  have eq : (j,n) = (i,encodeTy σ) := List.mem_singleton.mp h
  exact ⟨σ,(congrArg Prod.snd eq).symm⟩

private theorem joinSlots {a b : Requirement} (left : TypeSlots a) (right : TypeSlots b) :
    TypeSlots (join a b) := by
  intro i n h
  exact (List.mem_append.mp h).elim (left i n) (right i n)

private theorem restrictSlots (ok : Bool) {r : Requirement} (wellFormed : TypeSlots r) :
    TypeSlots (restrict ok r) := wellFormed

private theorem dischargeSlots (ty : Nat) (xs : List (Nat × Nat)) :
    TypeSlots (true,xs) → TypeSlots (discharge ty xs) := by
  induction xs with
  | nil => intro _; exact emptySlots
  | cons p xs ih =>
    intro all
    have rest := ih (fun i n h => all i n (List.mem_cons_of_mem _ h))
    rcases p with ⟨_ | i,n⟩
    · exact restrictSlots _ rest
    · have entry : (i+1,n) ∈ ((true,(i+1,n)::xs) : Requirement).2 := List.mem_cons_self
      obtain ⟨σ,rfl⟩ := all (i+1) n entry
      exact joinSlots (slotType i σ) rest

mutual
private theorem termSlots : ∀ Q : NTerm, TypeSlots (requirements (encodeTerm Q)).1
  | .free σ x => by
    simpa only [encodeTerm,nodeTerm,termParts] using emptySlots
  | .bound σ i => by
    simpa only [encodeTerm,nodeTerm,termParts,List.getD_cons_succ,List.getD_cons_zero] using
      slotType i σ
  | .lam σ Q => by
    have row := childValue 2 [encodeTy σ,encodeTerm Q] (encodeTerm Q) (by simp)
    rw [encodeTerm,nodeTerm]
    simp only [termParts,List.getD_cons_succ,List.getD_cons_zero,row]
    exact restrictSlots _ (dischargeSlots _ _ (termSlots Q))
  | .bottom σ => by
    simpa only [encodeTerm,nodeTerm,termParts] using emptySlots
  | .ordinary f qs => by
    have row := childValue 4 [NumberedWindowArithmeticHeadCode.encodeHead f,encodeArgs qs] (encodeArgs qs) (by simp)
    rw [encodeTerm,nodeTerm]
    simp only [termParts,List.getD_cons_succ,List.getD_cons_zero,row]
    exact restrictSlots _ (argsSlots qs)
  | .numbered f τ k qs es => by
    let fields := [NumberedWindowArithmeticHeadCode.encodeHead f,encodeTy τ,k,encodeArgs qs,encodeArgs es]
    have baseRow := childValue 5 fields (encodeArgs qs) (by simp [fields])
    have extrasRow := childValue 5 fields (encodeArgs es) (by simp [fields])
    change TypeSlots (requirements (encodeNode 5 fields)).1
    rw [nodeTerm]
    simp only [fields,termParts,List.getD_cons_succ,List.getD_cons_zero,baseRow,extrasRow]
    exact restrictSlots _ (joinSlots (argsSlots qs) (argsSlots es))
  | .auxApp σ τ Q A => by
    let fields := [encodeTy σ,encodeTy τ,encodeTerm Q,encodeTerm A]
    have fnRow := childValue 6 fields (encodeTerm Q) (by simp [fields])
    have argRow := childValue 6 fields (encodeTerm A) (by simp [fields])
    change TypeSlots (requirements (encodeNode 6 fields)).1
    rw [nodeTerm]
    simp only [fields,termParts,List.getD_cons_succ,List.getD_cons_zero,fnRow,argRow]
    exact joinSlots (restrictSlots _ (termSlots Q)) (restrictSlots _ (termSlots A))

private theorem argsSlots : ∀ qs : NArgs, TypeSlots (requirements (encodeArgs qs)).2
  | .nil => emptySlots
  | .cons Q qs => by
    change TypeSlots (requirements (pair (encodeTerm Q) (encodeArgs qs)+1)).2
    rw [argsCell]
    exact joinSlots (termSlots Q) (argsSlots qs)
end

theorem exact_DecodedSourceSlots (ctx : List Nat) (Q : NTerm)
    (yes : holds (fun i => ctx[i]?) (requirements (encodeTerm Q)).1 = true) :
    termOK (decodedBoundContext ctx) Q = true := by
  rw [← exact_LiteralLexicalRequirements.1 (decodedBoundContext ctx) Q]
  simp only [holds,Bool.and_eq_true,List.all_eq_true] at yes ⊢
  refine ⟨yes.1,?_⟩
  rintro ⟨i,n⟩ member
  have lookup : ctx[i]? = some n := beq_iff_eq.mp (yes.2 (i,n) member)
  obtain ⟨σ,rfl⟩ := termSlots Q i n member
  simp only [codeLookup,decodedBoundContext,lookup,Option.bind_some,exact_TyCodec.2.1,
    Option.map_some,beq_self_eq_true]

#print axioms exact_DecodedSourceSlots
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawWindowSlotsProofV1
