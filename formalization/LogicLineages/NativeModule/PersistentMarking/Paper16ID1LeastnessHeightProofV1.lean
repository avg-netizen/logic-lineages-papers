module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1LeastnessSequentTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1LeastnessContextProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1FiniteBoundsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1PositiveControlProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1TautologyHeightProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InitialControlProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16PohlersBHProofV2

public section
namespace LogicLineages.PersistentMarking.Paper16ID1LeastnessHeightProofV1

open LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open Paper16ID1ControlledDerivationTargetsV1 Paper16ID1ControlledArithmeticTargetsV1
open Paper16ID1FiniteBoundsTargetsV1 Paper16ID1LeastnessSequentTargetsV1
open Paper16ID1LeastnessContextProofV1 Paper16ID1FiniteBoundsProofV1 Paper16ID1PositiveControlProofV1
open Paper16ID1TautologyHeightProofV1 Paper16ID1InitialControlProofV1 Paper16PohlersBHProofV2
open Ordinal
open scoped Ordinal

theorem omega_below_power (a : Ordinal.{0}) : ω ≤ ω ^ (a + 1) := by
  calc
    ω = ω ^ (1 : Ordinal.{0}) := (opow_one _).symm
    _ ≤ ω ^ (a + 1) := (opow_le_opow_iff_right one_lt_omega0).mpr
      (by simpa only [zero_add] using add_le_add_left (zero_le : (0 : Ordinal.{0}) ≤ a) (1 : Ordinal.{0}))

theorem finite_below_power (a : Ordinal.{0}) (n : Nat) : (n : Ordinal.{0}) < ω ^ (a + 1) :=
  (natCast_lt_omega0 n).trans_le (omega_below_power a)

theorem power_tail_step (a b : Ordinal.{0}) (n : Nat) (below : b < a) :
    ω ^ (b + 1) + (n : Ordinal.{0}) < ω ^ (a + 1) := by
  have smaller : b + 1 ≤ a := by simpa only [Order.succ_eq_add_one] using Order.succ_le_iff.mpr below
  have exponents : b + 1 < a + 1 := smaller.trans_lt (Order.lt_add_one_iff.mpr le_rfl)
  exact (isPrincipal_add_omega0_opow (a + 1))
    ((opow_lt_opow_iff_right one_lt_omega0).mpr exponents) (finite_below_power a n)

theorem height_step (B : Positive (Fin 1)) {α : Type} (theta : Formula (α ⊕ Fin 1))
    (a b : Ordinal.{0}) (n : Nat) (below : b < a) :
    leastnessHeight B theta b + (n : Ordinal.{0}) < leastnessHeight B theta a := by
  change (leastnessBaseHeight B theta + ω ^ (b + 1)) + (n : Ordinal.{0}) < _
  rw [add_assoc]
  exact (add_lt_add_iff_left (leastnessBaseHeight B theta)).mpr (power_tail_step a b n below)

theorem base_finite_below (B : Positive (Fin 1)) {α : Type} (theta : Formula (α ⊕ Fin 1))
    (a : Ordinal.{0}) (n : Nat) :
    leastnessBaseHeight B theta + (n : Ordinal.{0}) < leastnessHeight B theta a :=
  (add_lt_add_iff_left (leastnessBaseHeight B theta)).mpr (finite_below_power a n)

theorem height_in_hull {H : OrdinalOperator} (arithmetic : ArithmeticHullLaws H) (X : Set Ordinal.{0})
    (B : Positive (Fin 1)) {α : Type} (theta : Formula (α ⊕ Fin 1)) (a : Ordinal.{0})
    (baseMember : leastnessBaseHeight B theta ∈ H X) (stageMember : a ∈ H X) : leastnessHeight B theta a ∈ H X :=
  arithmetic.add X _ baseMember _ (arithmetic.omegaPower X (a + 1)
    (arithmetic.add X a stageMember 1 (by simpa only [Nat.cast_one] using natural_member arithmetic X 1)))

theorem height_below (B : Positive (Fin 1)) {α : Type} (theta : Formula (α ⊕ Fin 1))
    (a : Ordinal.{0}) (bound : a ≤ largeStage) : leastnessHeight B theta a < heightLimit := by
  have largeBelow : largeStage < epsilon (largeStage + 1) := by
    calc
      largeStage = epsilon largeStage := exact_EpsilonOmegaEquation.symm
      _ < epsilon (largeStage + 1) := (isNormal_veblen 1).strictMono (Order.lt_add_one_iff.mpr le_rfl)
  have exponentBelow := successor_below_limit (bound.trans_lt largeBelow)
  have powerBelow : ω ^ (a + 1) < heightLimit := by
    have result := (opow_lt_opow_iff_right one_lt_omega0).mpr exponentBelow
    simpa only [heightLimit, omega0_opow_epsilon] using result
  have principal : IsPrincipal (· + ·) heightLimit := by
    change IsPrincipal (· + ·) (epsilon (largeStage + 1))
    simpa only [omega0_opow_epsilon] using isPrincipal_add_omega0_opow (epsilon (largeStage + 1))
  exact principal (base_height_below B theta) powerBelow

theorem large_height_member (B : Positive (Fin 1)) {α : Type} (theta : Formula (α ⊕ Fin 1)) :
    leastnessHeight B theta largeStage ∈ baseOperator ∅ :=
  height_in_hull base_arithmetic ∅ B theta largeStage (base_height_member B theta) (exact_SourceInitialControl 0).omegaMember

#print axioms height_step
#print axioms height_below
#print axioms large_height_member

end LogicLineages.PersistentMarking.Paper16ID1LeastnessHeightProofV1
