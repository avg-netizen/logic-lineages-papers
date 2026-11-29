module

public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalNormalSupportAdditionTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalNormalSupportProofV1
import Mathlib.SetTheory.Ordinal.Principal

/-! Frozen target SHA-256
afc5d90150e5c8ae0eade95de5fbf38fa131bcc79950876b284b0e87ce046fbc. -/

public section
namespace LogicLineages.PersistentMarking.Paper16OrdinalNormalSupportAdditionProofV1

open Ordinal
open scoped Ordinal
open Paper16OrdinalNormalSupportTargetsV1 Paper16OrdinalNormalSupportProofV1
open Paper16OrdinalNormalSupportAdditionTargetsV1

private theorem leading (a : O) (nonzero : a ≠ 0) :
    ∃ e c r : O, a = ω ^ e * c + r ∧
      CNF ω a = (e, c) :: CNF ω r ∧ 0 < c ∧ c < ω ∧
      r < ω ^ e ∧ r < a ∧ ω ^ e ≤ a := by
  let e := log ω a
  let c := a / ω ^ e
  let r := a % ω ^ e
  have cnf : CNF ω a = (e, c) :: CNF ω r := CNF.ne_zero nonzero
  have head : (e, c) ∈ CNF ω a := by rw [cnf]; exact List.mem_cons_self
  have below : r < ω ^ e :=
    mod_lt a (opow_ne_zero e (zero_lt_one.trans one_lt_omega0).ne')
  have bound : ω ^ e ≤ a := opow_log_le_self ω nonzero
  exact ⟨e, c, r, (div_add_mod a (ω ^ e)).symm, cnf,
    CNF.snd_pos head, CNF.snd_lt one_lt_omega0 head,
    below, below.trans_le bound, bound⟩

theorem exact_CnfAdditionExponents : CnfAdditionExponents := by
  intro a
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro b z member
    by_cases zeroA : a = 0
    · subst a
      exact Or.inr (by simpa only [zero_add] using member)
    by_cases zeroB : b = 0
    · subst b
      exact Or.inl (by simpa only [add_zero] using member)
    obtain ⟨ea, ca, ra, aEq, aCnf, caPos, caLt, raLt, raSmaller, powerA⟩ := leading a zeroA
    obtain ⟨eb, cb, rb, bEq, bCnf, cbPos, cbLt, rbLt, _, powerB⟩ := leading b zeroB
    rcases lt_trichotomy ea eb with lower | rfl | higher
    · have small : a < ω ^ eb := by
        rw [aEq]
        exact opow_mul_add_lt_opow caLt raLt lower
      have absorbed : a + b = b := add_of_omega0_opow_le small powerB
      exact Or.inr (by simpa only [absorbed] using member)
    · have absorbed : ra + b = b := add_of_omega0_opow_le raLt powerB
      have sum : a + b = ω ^ ea * (ca + cb) + rb := by
        rw [aEq, add_assoc, absorbed, bEq, ← add_assoc, ← mul_add]
      have coefficientPos : 0 < ca + cb := caPos.trans_le (le_self_add : ca ≤ ca + cb)
      have coefficientLt : ca + cb < ω := isPrincipal_add_omega0 caLt cbLt
      rw [sum, CNF.opow_mul_add one_lt_omega0 coefficientPos.ne' coefficientLt rbLt] at member
      simp only [List.map_cons, List.mem_cons] at member
      rcases member with rfl | tail
      · right
        rw [bCnf]
        simp only [List.map_cons, List.mem_cons]
        exact Or.inl True.intro
      · right
        rw [bCnf]
        simp only [List.map_cons, List.mem_cons]
        exact Or.inr tail
    · have small : b < ω ^ ea := by
        rw [bEq]
        exact opow_mul_add_lt_opow cbLt rbLt higher
      have inner : ra + b < ω ^ ea := (isPrincipal_add_omega0_opow ea) raLt small
      have sum : a + b = ω ^ ea * ca + (ra + b) := by rw [aEq, add_assoc]
      rw [sum, CNF.opow_mul_add one_lt_omega0 caPos.ne' caLt inner] at member
      simp only [List.map_cons, List.mem_cons] at member
      rcases member with rfl | tail
      · left
        rw [aCnf]
        simp only [List.map_cons, List.mem_cons]
        exact Or.inl True.intro
      · rcases ih ra raSmaller b z tail with left | right
        · left
          rw [aCnf]
          simp only [List.map_cons, List.mem_cons]
          exact Or.inr left
        · exact Or.inr right

private theorem cnfPower (a : O) : CNF ω (ω ^ a) = [(a, (1 : O))] := by
  simpa only [mul_one, add_zero, CNF.zero_right] using
    (CNF.opow_mul_add (b := ω) (e := a) (x := 1) (y := 0)
      one_lt_omega0 one_ne_zero one_lt_omega0
      (opow_pos a (zero_lt_one.trans one_lt_omega0)))

theorem exact_NormalSupportCnf : NormalSupportCnf := by
  classical
  intro a
  by_cases zero : a = 0
  · subst a
    rw [exact_NormalSupportZero, CNF.zero_right]
    simp
  by_cases fixed : ω ^ a = a
  · have cnf : CNF ω a = [(a, (1 : O))] := by simpa only [fixed] using cnfPower a
    simp [cnf]
  have notCritical : a ∉ Set.range gamma := by
    rintro ⟨i, rfl⟩
    apply fixed
    simpa only [veblen_gamma_zero, veblen_zero_apply] using
      (veblen_veblen_of_lt (gamma_pos : (0 : O) < gamma i) 0)
  have logSmaller : log ω a < a := by
    apply lt_of_le_of_ne (log_le_self ω a)
    intro equal
    apply fixed
    apply le_antisymm
    · simpa only [equal] using opow_log_le_self ω zero
    · exact right_le_opow a one_lt_omega0
  have each : ∀ p ∈ (CNF ω a).toFinset, p.1 < a := by
    intro p member
    exact (CNF.fst_le_log (List.mem_toFinset.mp member)).trans_lt logSmaller
  rw [normalSupport]
  simp only [if_neg zero, if_neg notCritical, if_neg fixed]
  apply Finset.ext
  intro g
  simp only [Finset.mem_biUnion]
  constructor
  · rintro ⟨p, member, supported⟩
    exact ⟨p, member, by simpa only [dif_pos (each p member)] using supported⟩
  · rintro ⟨p, member, supported⟩
    exact ⟨p, member, by simpa only [dif_pos (each p member)] using supported⟩

private theorem supportOfExponent (a e g : O)
    (exponent : e ∈ (CNF ω a).map Prod.fst) (supported : g ∈ normalSupport e) :
    g ∈ normalSupport a := by
  classical
  obtain ⟨p, member, equal⟩ := List.mem_map.mp exponent
  rw [exact_NormalSupportCnf a]
  refine Finset.mem_biUnion.mpr ⟨p, List.mem_toFinset.mpr member, ?_⟩
  simpa only [equal] using supported

theorem exact_NormalSupportAddition : NormalSupportAddition := by
  classical
  intro a b g supported
  rw [exact_NormalSupportCnf (a + b)] at supported
  obtain ⟨p, member, supported⟩ := Finset.mem_biUnion.mp supported
  have exponent : p.1 ∈ (CNF ω (a + b)).map Prod.fst :=
    List.mem_map.mpr ⟨p, List.mem_toFinset.mp member, rfl⟩
  rcases exact_CnfAdditionExponents a b p.1 exponent with left | right
  · exact Finset.mem_union.mpr (Or.inl (supportOfExponent a p.1 g left supported))
  · exact Finset.mem_union.mpr (Or.inr (supportOfExponent b p.1 g right supported))

#print axioms exact_CnfAdditionExponents
#print axioms exact_NormalSupportCnf
#print axioms exact_NormalSupportAddition

end LogicLineages.PersistentMarking.Paper16OrdinalNormalSupportAdditionProofV1
