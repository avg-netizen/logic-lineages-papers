module

public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalHullNormGenerationTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalRecursiveComponentsProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalNormalSupportAdditionProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalHullProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalHullCollapseProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalOmegaCriticalProofV1
import LogicLineages.NativeModule.PersistentMarking.ActualCollapseNormProof

public section
namespace LogicLineages.PersistentMarking.Paper16OrdinalHullNormGenerationProofV2

open Ordinal
open scoped Ordinal
open Paper16OrdinalHullTargetsV1 Paper16OrdinalHullCollapseTargetsV1 Paper16OrdinalHullOrderTargetsV1
open Paper16OrdinalHullProofV1 Paper16OrdinalHullCollapseProofV1
open Paper16OrdinalRecursiveComponentsProofV2 Paper16OrdinalNormalSupportTargetsV1
open Paper16OrdinalNormalSupportAdditionProofV1 Paper16OrdinalOmegaCriticalProofV1
open Paper16OrdinalHullNormGenerationTargetsV2

private theorem natMul {H : Set Ordinal.{0}} (zero : 0 ∈ H)
    (add : ∀ x ∈ H, ∀ y ∈ H, x + y ∈ H) {x : Ordinal.{0}} (hx : x ∈ H) :
    ∀ n : Nat, x * n ∈ H := by
  intro n
  induction n with
  | zero => simpa only [Nat.cast_zero, mul_zero] using zero
  | succ n ih =>
    simpa only [Nat.cast_add, Nat.cast_one, mul_add, mul_one] using add _ ih _ hx

theorem exact_RecursiveHullPrincipalProduct : RecursiveHullPrincipalProduct := by
  classical
  intro a x b hx hb
  let H := recursiveHull ω₁ a
  have closed := exact_HullClosure ω₁ a (fun c _ => recursiveCollapse ω₁ c)
  have supportB := (exact_RecursiveHullComponents a b).mp hb
  have exponents : ∀ p ∈ CNF ω b, p.1 ∈ H := by
    intro p hp
    apply (exact_RecursiveHullComponents a p.1).mpr
    intro g hg
    apply supportB g
    rw [exact_NormalSupportCnf b]
    exact Finset.mem_biUnion.mpr ⟨p, List.mem_toFinset.mpr hp, hg⟩
  have terms : ∀ p ∈ CNF ω b, ω ^ x * (ω ^ p.1 * p.2) ∈ H := by
    intro p hp
    obtain ⟨n, hn⟩ := lt_omega0.mp (CNF.snd_lt one_lt_omega0 hp)
    have sum : x + p.1 ∈ H := closed.2.2.1 x hx p.1 (exponents p hp)
    have power : ω ^ (x + p.1) ∈ H := by
      simpa only [H, recursiveHull, veblen_zero_apply] using closed.2.2.2.1 0 closed.1 _ sum
    simpa only [H, recursiveHull, ← mul_assoc, ← opow_add, hn] using natMul closed.1 closed.2.2.1 power n
  have build : ∀ L : List (Ordinal.{0} × Ordinal.{0}),
      (∀ p ∈ L, ω ^ x * (ω ^ p.1 * p.2) ∈ H) →
      ω ^ x * L.foldr (fun p r => ω ^ p.1 * p.2 + r) 0 ∈ H := by
    intro L
    induction L with
    | nil =>
      intro _
      simpa only [H, recursiveHull, List.foldr_nil, mul_zero] using closed.1
    | cons p L ih =>
      intro each
      rw [List.foldr_cons, mul_add]
      exact closed.2.2.1 _ (each p List.mem_cons_self) _
        (ih fun q hq => each q (List.mem_cons_of_mem p hq))
  simpa only [CNF.foldr] using build (CNF ω b) terms

theorem exact_RecursiveHullOmegaMonomial : RecursiveHullOmegaMonomial := by
  intro a e c he hc
  have closed := exact_HullClosure ω₁ a (fun b _ => recursiveCollapse ω₁ b)
  have fixedGamma := mem_range_gamma.mp exact_OmegaOneStrongCritical
  have fixed : ω ^ (ω₁ : Ordinal.{0}) = ω₁ := by
    simpa only [veblen_zero_apply, fixedGamma] using
      veblen_veblen_of_lt (show (0 : Ordinal.{0}) < ω₁ from
        omega0_pos.trans omega0_lt_omega_one) 0
  have product : (ω₁ : Ordinal.{0}) * e ∈ recursiveHull ω₁ a := by
    simpa only [fixed] using exact_RecursiveHullPrincipalProduct a ω₁ e closed.2.1 he
  simpa only [opow_mul, fixed] using exact_RecursiveHullPrincipalProduct a (ω₁ * e) c product hc

private theorem normZero : ActualCollapse.coefficientNorm 0 = 0 := by
  rw [ActualCollapse.norm_eq, CNF.zero_right]
  rfl

theorem exact_CountableCoefficientNorm : CountableCoefficientNorm := by
  intro b hb
  by_cases zero : b = 0
  · subst b
    exact normZero
  have hbIndex : b < ActualOmegaTower.omegaIndex := hb
  rw [ActualCollapse.norm_eq, CNF.of_lt zero hbIndex]
  simp [normZero]

theorem exact_NormBoundHullGeneration : NormBoundHullGeneration := by
  intro a b
  let H := recursiveHull ω₁ a
  have closed := exact_HullClosure ω₁ a (fun c _ => recursiveCollapse ω₁ c)
  have laws := exact_RecursiveCollapseLaws ω₁ a
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    intro below bound
    have terms : ∀ p ∈ CNF ActualOmegaTower.omegaIndex b,
        ActualOmegaTower.omegaIndex ^ p.1 * p.2 ∈ H := by
      intro p hp
      obtain ⟨smaller, coefficient, exponent⟩ := ActualCollapse.entry_le below hp
      have he : p.1 ∈ H := ih p.1 smaller (smaller.trans below) (exponent.trans_lt bound)
      have hc : p.2 ∈ H := laws.2.2.2 p.2 (coefficient.trans_lt bound)
      exact exact_RecursiveHullOmegaMonomial a p.1 p.2 he hc
    have build : ∀ L : List (Ordinal.{0} × Ordinal.{0}),
        (∀ p ∈ L, ActualOmegaTower.omegaIndex ^ p.1 * p.2 ∈ H) →
        L.foldr (fun p r => ActualOmegaTower.omegaIndex ^ p.1 * p.2 + r) 0 ∈ H := by
      intro L
      induction L with
      | nil =>
        intro _
        exact closed.1
      | cons p L ihL =>
        intro each
        exact closed.2.2.1 _ (each p List.mem_cons_self) _
          (ihL fun q hq => each q (List.mem_cons_of_mem p hq))
    simpa only [CNF.foldr] using build (CNF ActualOmegaTower.omegaIndex b) terms

#print axioms exact_RecursiveHullPrincipalProduct
#print axioms exact_RecursiveHullOmegaMonomial
#print axioms exact_CountableCoefficientNorm
#print axioms exact_NormBoundHullGeneration

end LogicLineages.PersistentMarking.Paper16OrdinalHullNormGenerationProofV2
