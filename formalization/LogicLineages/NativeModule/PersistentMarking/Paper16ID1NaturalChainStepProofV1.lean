module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1NaturalChainTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1UniformIdentityProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1FiniteBoundsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1TautologyHeightProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledTranslationIdentityProofV1
import Mathlib.Tactic.Tauto

public section
namespace LogicLineages.PersistentMarking.Paper16ID1NaturalChainStepProofV1

open LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryTranslationTargetsV1
open Paper16ID1InfinitaryDecompositionTargetsV1 Paper16ID1InfinitaryRankTargetsV1
open Paper16ID1ControlledDerivationTargetsV1 Paper16ID1FiniteBoundsTargetsV1
open Paper16ID1NaturalChainTargetsV1 Paper16ID1TautologyHeightTargetsV1
open Paper16ID1UniformIdentityProofV1 Paper16ID1FiniteBoundsProofV1
open Paper16ID1TautologyHeightProofV1 Paper16ID1ControlledTranslationIdentityProofV1

theorem chain_identity (B : Positive (Fin 1)) {α : Type} (theta : Formula (α ⊕ Fin 1))
    (v : α → Nat) (n : Nat) (Gamma : Set InfFormula)
    (positive : instanceFormula theta v n true ∈ Gamma) (negative : instanceFormula theta v n false ∈ Gamma) :
    ControlledDerivation B baseOperator (largeStage + ((formulaSize theta + 1 : Nat) : Ordinal.{0}))
      (tautologyHeight largeStage theta) Gamma :=
  raise_cut_rank (exact_ControlledTranslationIdentity B baseOperator base_skolem base_arithmetic
    largeStage (α ⊕ Fin 1) 0 theta (Sum.elim v ![n]) Fin.elim0 Gamma positive negative) zero_le

theorem counterexample_introduction (B : Positive (Fin 1)) {α : Type} (theta : Formula (α ⊕ Fin 1))
    (v : α → Nat) (n : Nat) (Gamma : Set InfFormula)
    (negative : instanceFormula theta v n false ∈ Gamma)
    (positive : instanceFormula theta v (n + 1) true ∈ Gamma)
    (present : counterexample theta v ∈ Gamma) :
    ControlledDerivation B baseOperator (largeStage + ((formulaSize theta + 1 : Nat) : Ordinal.{0}))
      (tautologyHeight largeStage theta + 2) Gamma := by
  let d := tautologyHeight largeStage theta
  let p := InfFormula.conjunction (instanceFormula theta v n true) (instanceFormula theta v (n + 1) false)
  have oneMember : d + 1 ∈ baseOperator ∅ := successor_member (tautology_height_base theta)
  have twoMember : d + 2 ∈ baseOperator ∅ := by
    simpa using base_arithmetic.add ∅ d (tautology_height_base theta)
      ((2 : Nat) : Ordinal.{0}) (natural_member base_arithmetic ∅ 2)
  have pairProof : ControlledDerivation B baseOperator (largeStage + ((formulaSize theta + 1 : Nat) : Ordinal.{0}))
      (d + 1) (insert p Gamma) := by
    refine .conjunction p (member_at oneMember _) (Set.mem_insert _ _) rfl (fun _ => d)
      (fun _ => Order.lt_add_one_iff.mpr le_rfl) ?_
    rintro ⟨side⟩
    cases side
    · apply chain_identity B theta v (n + 1)
      · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ positive)
      · exact Set.mem_insert _ _
    · apply chain_identity B theta v n
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ negative)
  refine .disjunction (counterexample theta v) (member_at twoMember Gamma) present rfl ⟨n⟩ ?_ ?_ pairProof
  · exact (Set.union_subset
      (translation_parameters_base theta (Sum.elim v ![n]) Fin.elim0 true)
      (translation_parameters_base theta (Sum.elim v ![n + 1]) Fin.elim0 false)).trans
        (base_skolem.monotone (Set.empty_subset _))
  · exact (add_lt_add_iff_left d).mpr (one_lt_two : (1 : Ordinal.{0}) < 2)

#print axioms counterexample_introduction

end LogicLineages.PersistentMarking.Paper16ID1NaturalChainStepProofV1
