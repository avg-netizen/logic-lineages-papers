module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1FiniteBoundsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1FiniteBoundsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledReductionSetupProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledBaseProofV1

public section
namespace LogicLineages.PersistentMarking.Paper16ID1UniformLogicalProofV1

open LogicLineages.OrdinalComparison.TerminationOrdering.PositiveArithmeticOperators
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryDecompositionTargetsV1
open Paper16ID1ControlledDerivationTargetsV1 Paper16ID1FiniteBoundsTargetsV1
open Paper16ID1FiniteBoundsProofV1 Paper16ID1ControlledReductionSetupProofV1

theorem uniform_disjunction {ι : Type} {B : Positive (Fin 1)}
    (Gamma : ι → Set InfFormula) (p q : ι → InfFormula) (side : Bool)
    (params : ∀ i, parameters (if side then p i else q i) ⊆ baseOperator ∅)
    (premise : UniformDerivable B (fun i => insert (if side then p i else q i) (Gamma i))) :
    UniformDerivable B (fun i => insert (.disjunction (p i) (q i)) (Gamma i)) := by
  obtain ⟨k, a, below, member, proofs⟩ := premise
  refine ⟨k, a + 1, successor_below_limit below, successor_member member, ?_⟩
  intro i
  refine .disjunction (.disjunction (p i) (q i)) (member_at (successor_member member) _)
    (Set.mem_insert _ _) rfl ⟨side⟩
    ((params i).trans (base_skolem.monotone (Set.empty_subset _)))
    (Order.lt_add_one_iff.mpr le_rfl) ?_
  exact controlled_weaken base_skolem (proofs i)
    (Set.insert_subset_insert (Set.subset_insert _ _))

theorem uniform_conjunction {ι : Type} {B : Positive (Fin 1)}
    (Gamma : ι → Set InfFormula) (p q : ι → InfFormula)
    (left : UniformDerivable B (fun i => insert (p i) (Gamma i)))
    (right : UniformDerivable B (fun i => insert (q i) (Gamma i))) :
    UniformDerivable B (fun i => insert (.conjunction (p i) (q i)) (Gamma i)) := by
  obtain ⟨k, a, aBelow, aMember, leftProof⟩ := left
  obtain ⟨l, b, bBelow, bMember, rightProof⟩ := right
  have leftRank : largeStage + (k : Ordinal.{0}) ≤ largeStage + ((k + l : Nat) : Ordinal.{0}) := by
    apply (Ordinal.add_le_add_iff_left largeStage).mpr
    exact_mod_cast Nat.le_add_right k l
  have rightRank : largeStage + (l : Ordinal.{0}) ≤ largeStage + ((k + l : Nat) : Ordinal.{0}) := by
    apply (Ordinal.add_le_add_iff_left largeStage).mpr
    exact_mod_cast Nat.le_add_left l k
  have heightMember := successor_member (max_height_member aMember bMember)
  refine ⟨k + l, max a b + 1, successor_below_limit (max_lt aBelow bBelow), heightMember, ?_⟩
  intro i
  refine .conjunction (.conjunction (p i) (q i)) (member_at heightMember _) (Set.mem_insert _ _) rfl
    (fun index => if index.down then a else b) ?_ ?_
  · rintro ⟨side⟩
    cases side
    · exact (le_max_right a b).trans_lt (Order.lt_add_one_iff.mpr le_rfl)
    · exact (le_max_left a b).trans_lt (Order.lt_add_one_iff.mpr le_rfl)
  · rintro ⟨side⟩
    cases side
    · exact controlled_weaken base_skolem (raise_cut_rank (rightProof i) rightRank)
        (Set.insert_subset_insert (Set.subset_insert _ _))
    · exact controlled_weaken base_skolem (raise_cut_rank (leftProof i) leftRank)
        (Set.insert_subset_insert (Set.subset_insert _ _))

theorem uniform_universal {ι : Type} {B : Positive (Fin 1)}
    (Gamma : ι → Set InfFormula) (f : ι → Nat → InfFormula)
    (premise : UniformDerivable B (fun pair : ι × Nat => insert (f pair.1 pair.2) (Gamma pair.1))) :
    UniformDerivable B (fun i => insert (.universal (f i)) (Gamma i)) := by
  obtain ⟨k, a, below, member, proofs⟩ := premise
  refine ⟨k, a + 1, successor_below_limit below, successor_member member, ?_⟩
  intro i
  refine .conjunction (.universal (f i)) (member_at (successor_member member) _)
    (Set.mem_insert _ _) rfl (fun _ => a) (fun _ => Order.lt_add_one_iff.mpr le_rfl) ?_
  intro index
  exact controlled_weaken base_skolem (proofs (i, index.down))
    (Set.insert_subset_insert (Set.subset_insert _ _))

theorem uniform_existential {ι : Type} {B : Positive (Fin 1)}
    (Gamma : ι → Set InfFormula) (f : ι → Nat → InfFormula) (witness : ι → Nat)
    (params : ∀ i, parameters (f i (witness i)) ⊆ baseOperator ∅)
    (premise : UniformDerivable B (fun i => insert (f i (witness i)) (Gamma i))) :
    UniformDerivable B (fun i => insert (.existential (f i)) (Gamma i)) := by
  obtain ⟨k, a, below, member, proofs⟩ := premise
  refine ⟨k, a + 1, successor_below_limit below, successor_member member, ?_⟩
  intro i
  refine .disjunction (.existential (f i)) (member_at (successor_member member) _)
    (Set.mem_insert _ _) rfl ⟨witness i⟩
    ((params i).trans (base_skolem.monotone (Set.empty_subset _)))
    (Order.lt_add_one_iff.mpr le_rfl) ?_
  exact controlled_weaken base_skolem (proofs i)
    (Set.insert_subset_insert (Set.subset_insert _ _))

#print axioms uniform_disjunction
#print axioms uniform_conjunction
#print axioms uniform_universal
#print axioms uniform_existential

end LogicLineages.PersistentMarking.Paper16ID1UniformLogicalProofV1
