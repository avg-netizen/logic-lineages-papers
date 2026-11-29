module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1FiniteBoundsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledBaseProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledStructuralProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledReductionSetupProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledArithmeticProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InitialControlProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ProofHeightBoundProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16PohlersBHProofV2
import Lean.Elab.Tactic.Omega

public section
namespace LogicLineages.PersistentMarking.Paper16ID1FiniteBoundsProofV1

open LogicLineages.OrdinalComparison.TerminationOrdering.PositiveArithmeticOperators
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1ControlledDerivationTargetsV1
open Paper16ID1ControlledArithmeticTargetsV1 Paper16ID1FiniteBoundsTargetsV1
open Paper16ID1ControlledStructuralProofV1 Paper16ID1ControlledReductionSetupProofV1
open Paper16ID1ControlledArithmeticProofV1 Paper16ID1InitialControlProofV1
open Paper16ID1ProofHeightBoundProofV1 Paper16PohlersBHProofV2
open Ordinal
open scoped Ordinal

theorem base_skolem : SkolemLaws baseOperator :=
  Paper16ID1ControlledBaseProofV1.exact_SourceOperatorSkolem largeStage 0

theorem base_arithmetic : ArithmeticHullLaws baseOperator := exact_SourceOperatorArithmetic largeStage 0

theorem omega_multiply_large : ω * largeStage = largeStage := by
  have fixed : ω ^ largeStage = largeStage := by
    change ω ^ Ordinal.omega 1 = Ordinal.omega 1
    rw [← exact_EpsilonOmegaEquation]
    exact omega0_opow_epsilon _
  have principal : IsPrincipal (· + ·) largeStage := by
    simpa only [fixed] using isPrincipal_add_omega0_opow largeStage
  have oneBelow : (1 : Ordinal.{0}) < largeStage := by
    change 1 < Ordinal.omega 1
    rw [← exact_EpsilonOmegaEquation]
    exact one_lt_omega0.trans (omega0_lt_epsilon _)
  have oneAdd := (isPrincipal_add_iff_add_left_eq_self.mp principal) 1 oneBelow
  calc
    ω * largeStage = (ω ^ (1 : Ordinal.{0})) * (ω ^ largeStage) := by rw [opow_one, fixed]
    _ = ω ^ (1 + largeStage) := (opow_add _ _ _).symm
    _ = largeStage := by rw [oneAdd, fixed]

theorem successor_below_limit {a : Ordinal.{0}} (below : a < heightLimit) : a + 1 < heightLimit := by
  exact (epsilon_limit (largeStage + 1)).add_one_lt below

theorem successor_member {a : Ordinal.{0}} (member : a ∈ baseOperator ∅) : a + 1 ∈ baseOperator ∅ :=
  base_arithmetic.add ∅ a member 1
    (by simpa only [opow_zero] using base_arithmetic.omegaPower ∅ 0 (base_arithmetic.zero ∅))

theorem member_at {a : Ordinal.{0}} (member : a ∈ baseOperator ∅) (Gamma : Set InfFormula) :
    a ∈ baseOperator (sequentParameters Gamma) := base_skolem.monotone (Set.empty_subset _) member

theorem uniform_weaken {ι : Type} {B : Positive (Fin 1)} {Gamma Delta : ι → Set InfFormula}
    (derived : UniformDerivable B Gamma) (included : ∀ i, Gamma i ⊆ Delta i) : UniformDerivable B Delta := by
  obtain ⟨k, height, below, member, proofs⟩ := derived
  exact ⟨k, height, below, member, fun i => controlled_weaken base_skolem (proofs i) (included i)⟩

theorem raise_cut_rank {B rho sigma alpha Gamma}
    (derived : ControlledDerivation B baseOperator rho alpha Gamma) (below : rho ≤ sigma) :
    ControlledDerivation B baseOperator sigma alpha Gamma :=
  exact_ControlledStructural B baseOperator baseOperator base_skolem (fun _ => Set.Subset.rfl)
    rho sigma alpha alpha Gamma Gamma derived below le_rfl Set.Subset.rfl
    (Paper16ID1ControlledBaseProofV1.controlled_height_member derived)

theorem uniform_cut {ι : Type} {B : Positive (Fin 1)} (Gamma : ι → Set InfFormula)
    (p : ι → InfFormula) (s : Nat)
    (rankBound : ∀ i, rank (p i) < largeStage + (s : Ordinal.{0}))
    (params : ∀ i, parameters (p i) ⊆ baseOperator ∅)
    (left : UniformDerivable B (fun i => insert (p i) (Gamma i)))
    (right : UniformDerivable B (fun i => insert (dual (p i)) (Gamma i))) :
    UniformDerivable B Gamma := by
  obtain ⟨k, a, aBelow, aMember, leftProof⟩ := left
  obtain ⟨l, b, bBelow, bMember, rightProof⟩ := right
  let bound := k + l + s
  have leftRank : largeStage + (k : Ordinal.{0}) ≤ largeStage + (bound : Ordinal.{0}) := by
    apply (add_le_add_iff_left largeStage).mpr
    exact_mod_cast (show k ≤ bound by dsimp [bound]; omega)
  have rightRank : largeStage + (l : Ordinal.{0}) ≤ largeStage + (bound : Ordinal.{0}) := by
    apply (add_le_add_iff_left largeStage).mpr
    exact_mod_cast (show l ≤ bound by dsimp [bound]; omega)
  have cutRank : largeStage + (s : Ordinal.{0}) ≤ largeStage + (bound : Ordinal.{0}) := by
    apply (add_le_add_iff_left largeStage).mpr
    exact_mod_cast (show s ≤ bound by dsimp [bound]; omega)
  let height := max a b + 1
  have heightMember : height ∈ baseOperator ∅ := successor_member (max_height_member aMember bMember)
  refine ⟨bound, height, successor_below_limit (max_lt aBelow bBelow), heightMember, ?_⟩
  intro i
  exact .cut (p i) (member_at heightMember _)
    ((params i).trans (base_skolem.monotone (Set.empty_subset _)))
    ((rankBound i).trans_le cutRank)
    ((le_max_left a b).trans_lt (Order.lt_add_one_iff.mpr le_rfl)) ((le_max_right a b).trans_lt (Order.lt_add_one_iff.mpr le_rfl))
    (raise_cut_rank (leftProof i) leftRank) (raise_cut_rank (rightProof i) rightRank)

#print axioms omega_multiply_large
#print axioms uniform_weaken
#print axioms uniform_cut

end LogicLineages.PersistentMarking.Paper16ID1FiniteBoundsProofV1
