module

public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalNativeB0VeblenTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalNativeB0ProofV2
import all LogicLineages.PersistentMarking.OrdinalArithmeticOrbitProof
import all LogicLineages.PersistentMarking.OrdinalOmegaOrbitProof

public section
namespace LogicLineages.PersistentMarking.Paper16OrdinalNativeB0VeblenProofV1

open Ordinal
open scoped Ordinal
open OrdinalRealizationTargets OrdinalArithmeticOrbitProof OrdinalOmegaOrbitProof
open NativeTowerTargets Paper16OrdinalNativeB0TargetsV2 Paper16OrdinalNativeB0ProofV2
open Paper16OrdinalNativeB0VeblenTargetsV1

theorem exact_VeblenPositiveLimits : VeblenPositiveLimits := by
  intro x nonzero a
  have fixed : ω ^ veblen x a = veblen x a := by
    simpa only [veblen_zero_apply] using
      veblen_veblen_of_lt (pos_iff_ne_zero.mpr nonzero) a
  rw [← fixed]
  exact isSuccLimit_opow_left isSuccLimit_omega0 veblen_pos.ne'

theorem exact_NativeB0VeblenSuccessor : NativeB0VeblenSuccessor := by
  intro x nonzero h next
  rw [veblen_add_one]
  exact exact_NativeB0NextDerivative (veblen x) (isNormal_veblen x)
    (exact_VeblenPositiveLimits x nonzero) h next

private theorem rangeVeblenOne (a : Ordinal.{0}) :
    a ∈ Set.range (veblen 1) ↔ ω ^ a = a := by
  simp only [mem_range_veblen (show (1 : Ordinal.{0}) ≠ 0 from one_ne_zero),
    Order.lt_one_iff, forall_eq, veblen_zero_apply]

private theorem nextSeed (pow : CountableOrdinal → CountableOrdinal)
    (hpow : ∀ a, (pow a).val = ω ^ a.val) :
    NextRange (veblen 1) (fixValue successorValue pow) := by
  intro z
  simpa only [rangeVeblenOne] using
    nextLeast successorValue pow (fun _ => rfl) hpow z

theorem exact_NativeB0NextCalibration : NativeB0NextCalibration := by
  intro pow hpow
  simpa only [one_add_one_eq_two] using
    exact_NativeB0VeblenSuccessor 1 one_ne_zero (fixValue successorValue pow) (nextSeed pow hpow)

theorem exact_NativeB0FiniteCalibration : NativeB0FiniteCalibration := by
  intro pow hpow n
  induction n with
  | zero =>
    simpa only [Function.iterate_zero, id_eq, Nat.cast_zero, zero_add] using nextSeed pow hpow
  | succ n ih =>
    have nonzero : (n : Ordinal.{0}) + 1 ≠ 0 :=
      (Order.lt_add_one_iff.mpr (show (0 : Ordinal.{0}) ≤ n from zero_le)).ne'
    have step := exact_NativeB0VeblenSuccessor (n + 1) nonzero
      ((towerValue (fixValue successorValue) 0)^[n] (fixValue successorValue pow)) ih
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_succ, Function.iterate_succ_apply'] using step

#print axioms exact_VeblenPositiveLimits
#print axioms exact_NativeB0VeblenSuccessor
#print axioms exact_NativeB0NextCalibration
#print axioms exact_NativeB0FiniteCalibration

end LogicLineages.PersistentMarking.Paper16OrdinalNativeB0VeblenProofV1
