module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1PartialCutEliminationTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InfinitaryReductionProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InfinitaryDerivationProofV1

public section
namespace LogicLineages.PersistentMarking.Paper16ID1PartialCutEliminationProofV1

open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryDerivationTargetsV1
open Paper16ID1PartialCutEliminationTargetsV1
open Paper16ID1InfinitaryReductionProofV1 Paper16ID1InfinitaryDerivationProofV1
open Ordinal
open scoped Ordinal

theorem exact_SingleCutElimination : SingleCutElimination := by
  intro B rho alpha Gamma derived
  induction derived with
  | @conjunction alpha Gamma p member conj heights below premises ih =>
    exact .conjunction p member conj (fun i => ω ^ heights i)
      (fun i => (opow_lt_opow_iff_right one_lt_omega0).mpr (below i)) ih
  | disjunction p member disj i below premise ih =>
    exact .disjunction p member disj i ((opow_lt_opow_iff_right one_lt_omega0).mpr below) ih
  | @cut alpha beta gamma Gamma p cutBound leftBelow rightBelow left right ihLeft ihRight =>
    have rankBound : rank p ≤ rho := Order.lt_succ_iff.mp cutBound
    have leftLt : ω ^ beta < ω ^ alpha := (opow_lt_opow_iff_right one_lt_omega0).mpr leftBelow
    have rightLt : ω ^ gamma < ω ^ alpha := (opow_lt_opow_iff_right one_lt_omega0).mpr rightBelow
    have bound : max (ω ^ beta + ω ^ gamma) (ω ^ gamma + ω ^ beta) < ω ^ alpha :=
      max_lt ((isPrincipal_add_omega0_opow alpha) leftLt rightLt)
        ((isPrincipal_add_omega0_opow alpha) rightLt leftLt)
    exact exact_InfinitaryHeightMonotone B rho _ _ _
      (exact_CutReduction B rho p rankBound (ω ^ beta) (ω ^ gamma) Gamma ihLeft ihRight) bound.le

theorem exact_FiniteCutElimination : FiniteCutElimination := by
  intro B rho n
  induction n generalizing rho with
  | zero => intro alpha Gamma derived; simpa only [Nat.cast_zero, add_zero, exponentialHeight] using derived
  | succ n ih =>
    intro alpha Gamma derived
    have shifted : rho + ((n + 1 : Nat) : Ordinal.{0}) = (rho + 1) + (n : Ordinal.{0}) := by
      rw [Nat.cast_add, Nat.cast_one, add_assoc]
      congr 1
      exact_mod_cast (Nat.add_comm n 1)
    have previous := ih (rho + 1) alpha Gamma (by rw [← shifted]; exact derived)
    exact exact_SingleCutElimination B rho (exponentialHeight alpha n) Gamma previous

#print axioms exact_SingleCutElimination
#print axioms exact_FiniteCutElimination

end LogicLineages.PersistentMarking.Paper16ID1PartialCutEliminationProofV1
