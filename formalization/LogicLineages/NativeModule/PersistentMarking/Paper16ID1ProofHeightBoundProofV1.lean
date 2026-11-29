module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ProofHeightBoundTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16PohlersBHProofV2

public section
namespace LogicLineages.PersistentMarking.Paper16ID1ProofHeightBoundProofV1

open Paper16ID1TautologyHeightTargetsV1 Paper16ID1PartialCutEliminationTargetsV1
open Paper16ID1ProofHeightBoundTargetsV1 Paper16PohlersBHProofV2
open Ordinal
open scoped Ordinal

theorem epsilon_limit (xi : Ordinal.{0}) : Order.IsSuccLimit (epsilon xi) := by
  have positive : 0 < epsilon xi := omega0_pos.trans (omega0_lt_epsilon xi)
  simpa only [omega0_opow_epsilon] using
    isSuccLimit_opow_left isSuccLimit_omega0 (ne_of_gt positive)

theorem exact_TautologyBelowEpsilon : TautologyBelowEpsilon := by
  intro xi a below alpha n phi
  have baseLt : tautologyBase a phi < epsilon xi := by
    unfold tautologyBase
    split
    · have result := (opow_lt_opow_iff_right one_lt_omega0).mpr ((epsilon_limit xi).succ_lt below)
      simpa only [omega0_opow_epsilon, Order.succ_eq_add_one] using result
    · exact omega0_pos.trans (omega0_lt_epsilon xi)
  have finiteLt := natCast_lt_epsilon (2 * Paper16ID1InfinitaryRankTargetsV1.formulaSize phi) xi
  have principal : IsPrincipal (· + ·) (epsilon xi) := by
    simpa only [omega0_opow_epsilon] using isPrincipal_add_omega0_opow (epsilon xi)
  exact principal baseLt finiteLt

theorem exact_CutHeightsBelowEpsilon : CutHeightsBelowEpsilon := by
  intro xi a below n
  induction n with
  | zero => exact below
  | succ n ih =>
    have result := (opow_lt_opow_iff_right one_lt_omega0).mpr ih
    simpa only [exponentialHeight, omega0_opow_epsilon] using result

theorem exact_TranslationHeightsBelowEndpoint : TranslationHeightsBelowEndpoint := by
  intro alpha n phi k
  have larger : (ω₁ : Ordinal.{0}) < epsilon (ω₁ + 1) := by
    calc
      (ω₁ : Ordinal.{0}) = epsilon ω₁ := exact_EpsilonOmegaEquation.symm
      _ < epsilon (ω₁ + 1) := (isNormal_veblen 1).strictMono (Order.lt_add_one_iff.mpr le_rfl)
  rw [exact_EndpointEpsilonEquation]
  exact exact_CutHeightsBelowEpsilon (ω₁ + 1) _
    (exact_TautologyBelowEpsilon (ω₁ + 1) ω₁ larger alpha n phi) k

#print axioms exact_TautologyBelowEpsilon
#print axioms exact_CutHeightsBelowEpsilon
#print axioms exact_TranslationHeightsBelowEndpoint

end LogicLineages.PersistentMarking.Paper16ID1ProofHeightBoundProofV1
