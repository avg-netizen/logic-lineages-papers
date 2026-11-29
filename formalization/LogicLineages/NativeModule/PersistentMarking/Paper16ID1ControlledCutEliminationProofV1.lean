module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledCutEliminationTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledReductionProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledStructuralProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledBaseProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledArithmeticProofV1

public section
namespace LogicLineages.PersistentMarking.Paper16ID1ControlledCutEliminationProofV1

open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1ControlledDerivationTargetsV1
open Paper16ID1ControlledArithmeticTargetsV1 Paper16ID1PartialCutEliminationTargetsV1
open Paper16ID1ControlledCutEliminationTargetsV1
open Paper16ID1ControlledReductionProofV1 Paper16ID1ControlledStructuralProofV1
open Paper16ID1ControlledBaseProofV1 Paper16ID1ControlledArithmeticProofV1
open Ordinal
open scoped Ordinal

theorem exact_ControlledSingleCutElimination : ControlledSingleCutElimination := by
  intro B H laws arithmetic rho alpha Gamma derived
  induction derived with
  | @conjunction alpha Gamma p heightMember member conj heights below premises ih =>
    exact .conjunction p (arithmetic.omegaPower _ alpha heightMember) member conj (fun i => ω ^ heights i)
      (fun i => (opow_lt_opow_iff_right one_lt_omega0).mpr (below i)) ih
  | @disjunction alpha beta Gamma p heightMember member disj i params below premise ih =>
    exact .disjunction p (arithmetic.omegaPower _ alpha heightMember) member disj i params
      ((opow_lt_opow_iff_right one_lt_omega0).mpr below) ih
  | @cut alpha beta gamma Gamma p heightMember params cutBound leftBelow rightBelow left right ihLeft ihRight =>
    have rankBound : rank p ≤ rho := Order.lt_succ_iff.mp cutBound
    have leftLt : ω ^ beta < ω ^ alpha := (opow_lt_opow_iff_right one_lt_omega0).mpr leftBelow
    have rightLt : ω ^ gamma < ω ^ alpha := (opow_lt_opow_iff_right one_lt_omega0).mpr rightBelow
    have bound : max (ω ^ beta + ω ^ gamma) (ω ^ gamma + ω ^ beta) < ω ^ alpha :=
      max_lt ((isPrincipal_add_omega0_opow alpha) leftLt rightLt)
        ((isPrincipal_add_omega0_opow alpha) rightLt leftLt)
    exact exact_ControlledStructural B H H laws (fun _ => Set.Subset.rfl) rho rho _ _ Gamma Gamma
      (exact_ControlledCutReduction B H laws arithmetic rho p rankBound (ω ^ beta) (ω ^ gamma) Gamma params ihLeft ihRight)
      le_rfl bound.le Set.Subset.rfl (arithmetic.omegaPower _ alpha heightMember)

theorem exact_ControlledFiniteCutElimination : ControlledFiniteCutElimination := by
  intro B H laws arithmetic rho n
  induction n generalizing rho with
  | zero => intro alpha Gamma derived; simpa only [Nat.cast_zero, add_zero, exponentialHeight] using derived
  | succ n ih =>
    intro alpha Gamma derived
    have shifted : rho + ((n + 1 : Nat) : Ordinal.{0}) = (rho + 1) + (n : Ordinal.{0}) := by
      rw [Nat.cast_add, Nat.cast_one, add_assoc]
      congr 1
      exact_mod_cast (Nat.add_comm n 1)
    have previous := ih (rho + 1) alpha Gamma (by rw [← shifted]; exact derived)
    exact exact_ControlledSingleCutElimination B H laws arithmetic rho (exponentialHeight alpha n) Gamma previous

theorem exact_SourceFiniteCutElimination : SourceFiniteCutElimination := by
  intro Omega a B rho n alpha Gamma
  exact exact_ControlledFiniteCutElimination B _ (exact_SourceOperatorSkolem Omega a)
    (exact_SourceOperatorArithmetic Omega a) rho n alpha Gamma

#print axioms exact_ControlledSingleCutElimination
#print axioms exact_ControlledFiniteCutElimination
#print axioms exact_SourceFiniteCutElimination

end LogicLineages.PersistentMarking.Paper16ID1ControlledCutEliminationProofV1
