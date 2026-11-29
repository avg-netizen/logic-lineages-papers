module

public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalNormalSupportTargetsV1

/-! Frozen target SHA-256
00eb749decb7d88b1e2a613746005b40b99e96d55271409752df5aa2b30b7881.
Explicit finite generating support; the operation laws and canonical SC
comparison are not asserted by these aliases. -/

public section
namespace LogicLineages.PersistentMarking.Paper16OrdinalNormalSupportProofV1

open Ordinal
open scoped Ordinal
open Paper16OrdinalNormalSupportTargetsV1

theorem exact_NormalSupportZero : NormalSupportZero := by
  classical
  change normalSupport 0 = ∅
  rw [normalSupport]
  simp only [if_pos rfl]

theorem exact_NormalSupportCriticalRoot : NormalSupportCriticalRoot := by
  classical
  intro a critical
  have nonzero : a ≠ 0 := by
    obtain ⟨i, rfl⟩ := critical
    exact gamma_ne_zero
  rw [normalSupport]
  simp only [if_neg nonzero, if_pos critical]

theorem exact_NormalSupportElements : NormalSupportElements := by
  classical
  intro a
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro g member
    rw [normalSupport] at member
    by_cases zero : a = 0
    · simp only [if_pos zero, Finset.not_mem_empty] at member
    simp only [if_neg zero] at member
    by_cases critical : a ∈ Set.range gamma
    · simp only [if_pos critical, Finset.mem_singleton] at member
      subst g
      exact ⟨critical, le_rfl⟩
    simp only [if_neg critical] at member
    by_cases fixed : ω ^ a = a
    · simp only [if_pos fixed] at member
      rcases Finset.mem_union.mp member with left | right
      · by_cases smaller : invVeblen₁ a < a
        · simp only [dif_pos smaller] at left
          have prior := ih _ smaller g left
          exact ⟨prior.1, prior.2.trans smaller.le⟩
        · simp only [dif_neg smaller, Finset.not_mem_empty] at left
      · by_cases smaller : invVeblen₂ a < a
        · simp only [dif_pos smaller] at right
          have prior := ih _ smaller g right
          exact ⟨prior.1, prior.2.trans smaller.le⟩
        · simp only [dif_neg smaller, Finset.not_mem_empty] at right
    · simp only [if_neg fixed] at member
      obtain ⟨p, _, member⟩ := Finset.mem_biUnion.mp member
      by_cases smaller : p.1 < a
      · simp only [dif_pos smaller] at member
        have prior := ih _ smaller g member
        exact ⟨prior.1, prior.2.trans smaller.le⟩
      · simp only [dif_neg smaller, Finset.not_mem_empty] at member

private theorem closedNatMul {H : Set O}
    (zero : 0 ∈ H) (add : ∀ x ∈ H, ∀ y ∈ H, x + y ∈ H)
    {a : O} (member : a ∈ H) : ∀ n : Nat, a * n ∈ H := by
  intro n
  induction n with
  | zero => simpa only [Nat.cast_zero, mul_zero] using zero
  | succ n ih =>
    simpa only [Nat.cast_add, Nat.cast_one, mul_add, mul_one] using add _ ih _ member

theorem exact_NormalSupportGeneration : NormalSupportGeneration := by
  classical
  intro a
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro H zeroH add phi included
    by_cases zero : a = 0
    · subst a
      exact zeroH
    by_cases critical : a ∈ Set.range gamma
    · exact included a (by rw [exact_NormalSupportCriticalRoot a critical]; simp)
    have equation := normalSupport.eq_def a
    simp only [if_neg zero, if_neg critical] at equation
    by_cases fixed : ω ^ a = a
    · have first : invVeblen₁ a < a := invVeblen₁_lt_iff.mpr ⟨zero, critical⟩
      have second : invVeblen₂ a < a := by simpa only [fixed] using invVeblen₂_lt a
      simp only [if_pos fixed, dif_pos first, dif_pos second] at equation
      have left : invVeblen₁ a ∈ H := by
        apply ih _ first H zeroH add phi
        intro g member
        apply included g
        rw [equation]
        exact Finset.mem_union.mpr (Or.inl member)
      have right : invVeblen₂ a ∈ H := by
        apply ih _ second H zeroH add phi
        intro g member
        apply included g
        rw [equation]
        exact Finset.mem_union.mpr (Or.inr member)
      have both := phi _ left _ right
      simpa only [veblen_invVeblen₁_invVeblen₂, fixed] using both
    · simp only [if_neg fixed] at equation
      have logSmaller : log ω a < a := by
        apply lt_of_le_of_ne (log_le_self ω a)
        intro equal
        apply fixed
        apply le_antisymm
        · simpa only [equal] using opow_log_le_self ω zero
        · exact right_le_opow a one_lt_omega0
      have each : ∀ p ∈ CNF ω a, ω ^ p.1 * p.2 ∈ H := by
        intro p member
        have smaller : p.1 < a := (CNF.fst_le_log member).trans_lt logSmaller
        have exponent : p.1 ∈ H := by
          apply ih _ smaller H zeroH add phi
          intro g supported
          apply included g
          rw [equation]
          apply Finset.mem_biUnion.mpr
          refine ⟨p, List.mem_toFinset.mpr member, ?_⟩
          simpa only [dif_pos smaller] using supported
        have power : ω ^ p.1 ∈ H := by
          simpa only [veblen_zero_apply] using phi 0 zeroH p.1 exponent
        obtain ⟨n, coefficient⟩ := lt_omega0.mp (CNF.snd_lt one_lt_omega0 member)
        rw [coefficient]
        exact closedNatMul zeroH add power n
      have fold : ∀ l : List (O × O),
          (∀ p ∈ l, ω ^ p.1 * p.2 ∈ H) →
          l.foldr (fun p r => ω ^ p.1 * p.2 + r) 0 ∈ H := by
        intro l
        induction l with
        | nil => intro _; exact zeroH
        | cons p tail ih =>
          intro all
          exact add _ (all p (by simp)) _
            (ih (fun q member => all q (by simp only [List.mem_cons]; exact Or.inr member)))
      simpa only [CNF.foldr] using fold (CNF ω a) each

#print axioms exact_NormalSupportZero
#print axioms exact_NormalSupportCriticalRoot
#print axioms exact_NormalSupportElements
#print axioms exact_NormalSupportGeneration

end LogicLineages.PersistentMarking.Paper16OrdinalNormalSupportProofV1
