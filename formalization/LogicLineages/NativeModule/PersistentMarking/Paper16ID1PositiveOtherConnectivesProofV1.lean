module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1PositiveMonotonicityTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1PositiveControlProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledBaseProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledReductionSetupProofV1

public section
namespace LogicLineages.PersistentMarking.Paper16ID1PositiveOtherConnectivesProofV1

open LogicLineages.OrdinalComparison.TerminationOrdering.PositiveArithmeticOperators
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryDecompositionTargetsV1
open Paper16ID1ControlledDerivationTargetsV1 Paper16ID1ControlledArithmeticTargetsV1
open Paper16ID1PositiveControlProofV1 Paper16ID1ControlledBaseProofV1 Paper16ID1ControlledReductionSetupProofV1

theorem guarded_monotone {B H rho eta Gamma} (laws : SkolemLaws H) (arithmetic : ArithmeticHullLaws H)
    (height : eta ∈ H ∅) (a p q : InfFormula) (aClosed : parameters a ⊆ H ∅) (qClosed : parameters q ⊆ H ∅)
    (identity : ControlledDerivation B H rho eta (insert (dual a) (insert a Gamma)))
    (implication : ControlledDerivation B H rho eta (insert (dual p) (insert q Gamma))) :
    ControlledDerivation B H rho (eta + ((3 : Nat) : Ordinal.{0}))
      (insert (dual (.disjunction a p)) (insert (.disjunction a q) Gamma)) := by
  have first : ControlledDerivation B H rho (eta + ((1 : Nat) : Ordinal.{0}))
      (insert (dual a) (insert (.disjunction a q) Gamma)) := by
    apply swap laws
    apply disjunction_at laws (finite_member arithmetic height 1) ?_ a q true aClosed (swap laws identity)
    simpa only [Nat.cast_zero, add_zero] using finite_below eta (by decide : 0 < 1)
  have last : ControlledDerivation B H rho (eta + ((1 : Nat) : Ordinal.{0}))
      (insert (dual p) (insert (.disjunction a q) Gamma)) := by
    apply swap laws
    apply disjunction_at laws (finite_member arithmetic height 1) ?_ a q false qClosed (swap laws implication)
    simpa only [Nat.cast_zero, add_zero] using finite_below eta (by decide : 0 < 1)
  exact conjunction_at laws (finite_member arithmetic height 3) (finite_below eta (by decide : 1 < 3))
    (finite_below eta (by decide : 1 < 3)) (dual a) (dual p) first last

theorem universal_monotone {B H rho eta Gamma} (laws : SkolemLaws H) (arithmetic : ArithmeticHullLaws H)
    (height : eta ∈ H ∅) (f g : Nat → InfFormula) (closed : ∀ n, parameters (f n) ⊆ H ∅)
    (premises : ∀ n, ControlledDerivation B H rho eta (insert (dual (f n)) (insert (g n) Gamma))) :
    ControlledDerivation B H rho (eta + ((2 : Nat) : Ordinal.{0}))
      (insert (dual (.universal f)) (insert (.universal g) Gamma)) := by
  apply swap laws
  refine .conjunction (.universal g) (global_member laws (finite_member arithmetic height 2) _)
    (Set.mem_insert _ _) rfl (fun _ => eta + ((1 : Nat) : Ordinal.{0}))
    (fun _ => finite_below eta (by decide : 1 < 2)) ?_
  intro index
  have selected : ControlledDerivation B H rho (eta + ((1 : Nat) : Ordinal.{0}))
      (insert (dual (.universal f)) (insert (g index.down) Gamma)) := by
    refine .disjunction (beta := eta) (dual (.universal f)) (global_member laws (finite_member arithmetic height 1) _)
      (Set.mem_insert _ _) rfl ⟨index.down⟩ ?_ ?_ ?_
    · change parameters (dual (f index.down)) ⊆ _
      rw [parameters_dual]
      exact (closed index.down).trans (laws.monotone (Set.empty_subset _))
    · simpa only [Nat.cast_zero, add_zero] using finite_below eta (by decide : 0 < 1)
    · exact controlled_weaken laws (premises index.down) (Set.insert_subset_insert (Set.subset_insert _ _))
  exact controlled_weaken laws (swap laws selected) (Set.insert_subset_insert (Set.subset_insert _ _))

#print axioms guarded_monotone
#print axioms universal_monotone

end LogicLineages.PersistentMarking.Paper16ID1PositiveOtherConnectivesProofV1
