module

public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalNormAdditionTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalOmegaCriticalProofV1
import LogicLineages.NativeModule.PersistentMarking.ActualCollapseNormProof

public section
namespace LogicLineages.PersistentMarking.Paper16OrdinalNormAdditionProofV1

open Ordinal
open scoped Ordinal
open Paper16OrdinalNormAdditionTargetsV1 Paper16OrdinalOmegaCriticalProofV1

private theorem leading (B a : Ordinal.{0}) (base : 1 < B) (nonzero : a ≠ 0) :
    ∃ e c r : Ordinal.{0}, a = B ^ e * c + r ∧
      CNF B a = (e, c) :: CNF B r ∧ 0 < c ∧ c < B ∧
      r < B ^ e ∧ r < a ∧ B ^ e ≤ a := by
  let e := log B a
  let c := a / B ^ e
  let r := a % B ^ e
  have cnf : CNF B a = (e, c) :: CNF B r := CNF.ne_zero nonzero
  have head : (e, c) ∈ CNF B a := by rw [cnf]; exact List.mem_cons_self
  have below : r < B ^ e := mod_lt a (opow_ne_zero e (zero_lt_one.trans base).ne')
  have bound : B ^ e ≤ a := opow_log_le_self B nonzero
  exact ⟨e, c, r, (div_add_mod a (B ^ e)).symm, cnf, CNF.snd_pos head,
    CNF.snd_lt base head, below, below.trans_le bound, bound⟩

theorem exact_CnfBoundAddition : CnfBoundAddition := by
  intro B t base principalB principalT threshold K a
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro b ha hb
    by_cases zeroA : a = 0
    · subst a
      simpa only [zero_add] using hb
    by_cases zeroB : b = 0
    · subst b
      simpa only [add_zero] using ha
    obtain ⟨ea, ca, ra, aEq, aCnf, caPos, caLt, raLt, raSmaller, powerA⟩ := leading B a base zeroA
    obtain ⟨eb, cb, rb, bEq, bCnf, cbPos, cbLt, rbLt, _, powerB⟩ := leading B b base zeroB
    have headA := ha (ea, ca) (by rw [aCnf]; exact List.mem_cons_self)
    have headB := hb (eb, cb) (by rw [bCnf]; exact List.mem_cons_self)
    rcases lt_trichotomy ea eb with lower | rfl | higher
    · have small : a < B ^ eb := by
        rw [aEq]
        exact opow_mul_add_lt_opow caLt raLt lower
      have absorbed : a + b = b :=
        (isPrincipal_add_opow_of_isPrincipal_add principalB eb).add_eq_right_of_le small powerB
      simpa only [absorbed] using hb
    · have absorbed : ra + b = b :=
        (isPrincipal_add_opow_of_isPrincipal_add principalB ea).add_eq_right_of_le raLt powerB
      have sum : a + b = B ^ ea * (ca + cb) + rb := by
        rw [aEq, add_assoc, absorbed, bEq, ← add_assoc, ← mul_add]
      have coefficientPos : 0 < ca + cb := caPos.trans_le le_self_add
      have coefficientT : ca + cb < t := principalT headA.2 headB.2
      have coefficientB : ca + cb < B := coefficientT.trans_le threshold
      intro p hp
      rw [sum, CNF.opow_mul_add base coefficientPos.ne' coefficientB rbLt] at hp
      rcases List.mem_cons.mp hp with equal | tail
      · subst p
        exact ⟨headA.1, coefficientT⟩
      · apply hb p
        rw [bCnf]
        exact List.mem_cons_of_mem _ tail
    · have small : b < B ^ ea := by
        rw [bEq]
        exact opow_mul_add_lt_opow cbLt rbLt higher
      have inner : ra + b < B ^ ea :=
        (isPrincipal_add_opow_of_isPrincipal_add principalB ea) raLt small
      have sum : a + b = B ^ ea * ca + (ra + b) := by rw [aEq, add_assoc]
      intro p hp
      rw [sum, CNF.opow_mul_add base caPos.ne' caLt inner] at hp
      rcases List.mem_cons.mp hp with equal | tail
      · subst p
        exact headA
      · apply ih ra raSmaller b ?_ hb p tail
        intro q hq
        apply ha q
        rw [aCnf]
        exact List.mem_cons_of_mem _ hq

private theorem criticalPrincipal (t : Ordinal.{0}) (critical : t ∈ Set.range gamma) :
    IsPrincipal (· + ·) t := by
  obtain ⟨i, rfl⟩ := critical
  have fixed : ω ^ gamma i = gamma i := by
    simpa only [veblen_zero_apply, veblen_gamma_zero] using
      veblen_veblen_of_lt (gamma_pos : (0 : Ordinal.{0}) < gamma i) 0
  exact fixed ▸ isPrincipal_add_omega0_opow (gamma i)

theorem exact_CoefficientNormAddition : CoefficientNormAddition := by
  intro t critical smallT a b below boundA boundB
  have positive : 0 < t := by obtain ⟨i, rfl⟩ := critical; exact gamma_pos
  let K : Set Ordinal.{0} := {e | ActualCollapse.coefficientNorm e < t}
  have cnfBound : ∀ o : Ordinal.{0}, o < ActualOmegaTower.endpoint →
      ActualCollapse.coefficientNorm o < t → CnfBound ActualOmegaTower.omegaIndex t K o := by
    intro o ho hn p hp
    obtain ⟨_, hc, he⟩ := ActualCollapse.entry_le ho hp
    exact ⟨he.trans_lt hn, hc.trans_lt hn⟩
  have boundSum := exact_CnfBoundAddition ActualOmegaTower.omegaIndex t ActualCollapse.one_lt_index
    (criticalPrincipal _ exact_OmegaOneStrongCritical) (criticalPrincipal t critical) smallT.le K a b
    (cnfBound a ((le_self_add : a ≤ a + b).trans_lt below) boundA)
    (cnfBound b ((le_add_self : b ≤ a + b).trans_lt below) boundB)
  rw [ActualCollapse.norm_eq]
  apply ActualCollapse.foldr_max_lt positive
  intro v hv
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
  have bounds := boundSum p hp
  apply max_lt bounds.2
  split
  · exact bounds.1
  · exact positive

#print axioms exact_CnfBoundAddition
#print axioms exact_CoefficientNormAddition

end LogicLineages.PersistentMarking.Paper16OrdinalNormAdditionProofV1
