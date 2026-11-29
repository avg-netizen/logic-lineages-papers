module

public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalNativeB0TransfiniteTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalNativeB0VeblenProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalVeblenNextLimitProofV1
import all LogicLineages.PersistentMarking.OrdinalArithmeticOrbitProof
import all LogicLineages.PersistentMarking.OrdinalOmegaOrbitProof

public section
namespace LogicLineages.PersistentMarking.Paper16OrdinalNativeB0TransfiniteProofV1

open Ordinal
open OrdinalRealizationTargets OrdinalNativeIterationTargets OrdinalNativeOrbitProof
open OrdinalArithmeticOrbitProof OrdinalOmegaOrbitProof NativeTowerTargets
open Paper16OrdinalNativeB0TargetsV2 Paper16OrdinalNativeB0VeblenProofV1
open Paper16OrdinalVeblenNextLimitProofV1 Paper16OrdinalNativeB0TransfiniteTargetsV1

theorem exact_NativeB0TransfiniteCalibration : NativeB0TransfiniteCalibration := by
  intro pow hpow a
  let B := towerValue (fixValue successorValue) 0
  let Next := fixValue successorValue pow
  have equations := orbitEquations (tier 1) B Next
  have allStages : ∀ p : Ordinal.{0}, ∀ count : Countable {b : Ordinal.{0} // b < p},
      NextRange (veblen (1 + p)) (orbit (tier 1) B Next ⟨p, count⟩) := by
    intro p
    induction p using Ordinal.limitRecOn with
    | zero =>
      intro count
      rw [equations.1 ⟨0, count⟩ rfl]
      simpa only [Function.iterate_zero, id_eq, Nat.cast_zero, zero_add, add_zero] using
        exact_NativeB0FiniteCalibration pow hpow 0
    | add_one p ih =>
      intro count
      let stage : CountableOrdinal := ⟨p + 1, count⟩
      let previous := earlierStage stage ⟨p, Order.lt_add_one_iff.mpr le_rfl⟩
      change NextRange (veblen (1 + (p + 1))) (orbit (tier 1) B Next stage)
      rw [equations.2.1 previous stage rfl]
      have nonzero : (1 : Ordinal.{0}) + p ≠ 0 := (zero_lt_one.trans_le le_self_add).ne'
      have step := exact_NativeB0VeblenSuccessor (1 + p) nonzero
        (orbit (tier 1) B Next previous) (ih previous.property)
      simpa only [add_assoc] using step
    | limit p limit ih =>
      intro count
      let stage : CountableOrdinal := ⟨p, count⟩
      letI : Countable (EarlierStages stage) := count
      change NextRange (veblen (1 + p)) (orbit (tier 1) B Next stage)
      intro z
      have value : (orbit (tier 1) B Next stage z).val =
          ⨆ b : EarlierStages stage, (orbit (tier 1) B Next (earlierStage stage b) z).val :=
        (equations.2.2 stage limit) z
      have result := exact_CountableVeblenNextLimit stage limit z.val
        (fun b => (orbit (tier 1) B Next (earlierStage stage b) z).val)
        (fun b => ih b.val b.property (earlierStage stage b).property z)
      have absorb : 1 + p = p := one_add_of_omega0_le (omega0_le_of_isSuccLimit limit)
      change IsLeast {g : Ordinal.{0} | z.val < g ∧ g ∈ Set.range (veblen (1 + p))}
        (orbit (tier 1) B Next stage z).val
      rw [absorb, value]
      exact result
  exact allStages a.val a.property

theorem exact_NativeB0DiagonalCalibration : NativeB0DiagonalCalibration := by
  intro pow hpow a
  have least := exact_NativeB0TransfiniteCalibration pow hpow a NativeTowerTargets.zeroValue
  have upper : (orbit (tier 1) (towerValue (fixValue successorValue) 0)
      (fixValue successorValue pow) a NativeTowerTargets.zeroValue).val ≤ veblen (1 + a.val) 0 :=
    least.2 ⟨veblen_pos, ⟨0, rfl⟩⟩
  obtain ⟨i, hi⟩ := least.1.2
  exact le_antisymm upper ((isNormal_veblen (1 + a.val)).monotone
    (show (0 : Ordinal.{0}) ≤ i from zero_le) |>.trans_eq hi)

#print axioms exact_NativeB0TransfiniteCalibration
#print axioms exact_NativeB0DiagonalCalibration

end LogicLineages.PersistentMarking.Paper16OrdinalNativeB0TransfiniteProofV1
