module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1PositiveMonotonicityTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledBaseProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledReductionSetupProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1TautologyHeightProofV1

public section
namespace LogicLineages.PersistentMarking.Paper16ID1PositiveControlProofV1

open LogicLineages.OrdinalComparison.TerminationOrdering.PositiveArithmeticOperators
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryDecompositionTargetsV1
open Paper16ID1ControlledDerivationTargetsV1 Paper16ID1ControlledArithmeticTargetsV1
open Paper16ID1ControlledBaseProofV1 Paper16ID1ControlledReductionSetupProofV1 Paper16ID1TautologyHeightProofV1

theorem global_member {H : OrdinalOperator} (laws : SkolemLaws H) {a : Ordinal.{0}}
    (member : a ∈ H ∅) (Gamma : Set InfFormula) : a ∈ H (sequentParameters Gamma) :=
  laws.monotone (Set.empty_subset _) member

theorem finite_member {H : OrdinalOperator} (arithmetic : ArithmeticHullLaws H) {a : Ordinal.{0}}
    (member : a ∈ H ∅) (n : Nat) : a + (n : Ordinal.{0}) ∈ H ∅ :=
  arithmetic.add ∅ a member _ (natural_member arithmetic ∅ n)

theorem finite_below (a : Ordinal.{0}) {m n : Nat} (below : m < n) :
    a + (m : Ordinal.{0}) < a + (n : Ordinal.{0}) := by
  apply (add_lt_add_iff_left a).mpr
  exact_mod_cast below

theorem swap {B H rho alpha Gamma p q} (laws : SkolemLaws H)
    (derived : ControlledDerivation B H rho alpha (insert p (insert q Gamma))) :
    ControlledDerivation B H rho alpha (insert q (insert p Gamma)) :=
  controlled_weaken laws derived (by
    intro x member
    simp only [Set.mem_insert_iff] at member ⊢
    tauto)

theorem true_at {B H rho alpha Gamma} (laws : SkolemLaws H) (height : alpha ∈ H ∅) :
    ControlledDerivation B H rho alpha (insert (.literal true) Gamma) :=
  .conjunction (.literal true) (global_member laws height _) (Set.mem_insert _ _) rfl
    (fun i => nomatch i) (fun i => nomatch i) (fun i => nomatch i)

theorem conjunction_at {B H rho alpha beta gamma Gamma} (laws : SkolemLaws H)
    (height : alpha ∈ H ∅) (leftBelow : beta < alpha) (rightBelow : gamma < alpha)
    (p q : InfFormula)
    (left : ControlledDerivation B H rho beta (insert p Gamma))
    (right : ControlledDerivation B H rho gamma (insert q Gamma)) :
    ControlledDerivation B H rho alpha (insert (.conjunction p q) Gamma) := by
  refine .conjunction (.conjunction p q) (global_member laws height _) (Set.mem_insert _ _) rfl
    (fun i => if i.down then beta else gamma) ?_ ?_
  · rintro ⟨side⟩; cases side
    · exact rightBelow
    · exact leftBelow
  · rintro ⟨side⟩; cases side
    · exact controlled_weaken laws right (Set.insert_subset_insert (Set.subset_insert _ _))
    · exact controlled_weaken laws left (Set.insert_subset_insert (Set.subset_insert _ _))

theorem disjunction_at {B H rho alpha beta Gamma} (laws : SkolemLaws H)
    (height : alpha ∈ H ∅) (below : beta < alpha) (p q : InfFormula) (side : Bool)
    (params : parameters (if side then p else q) ⊆ H ∅)
    (premise : ControlledDerivation B H rho beta (insert (if side then p else q) Gamma)) :
    ControlledDerivation B H rho alpha (insert (.disjunction p q) Gamma) :=
  .disjunction (.disjunction p q) (global_member laws height _) (Set.mem_insert _ _) rfl ⟨side⟩
    (params.trans (laws.monotone (Set.empty_subset _))) below
    (controlled_weaken laws premise (Set.insert_subset_insert (Set.subset_insert _ _)))

#print axioms conjunction_at
#print axioms disjunction_at

end LogicLineages.PersistentMarking.Paper16ID1PositiveControlProofV1
