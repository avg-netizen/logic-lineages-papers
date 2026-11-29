module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1FiniteBoundsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1FiniteBoundsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1TautologyHeightProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledTranslationIdentityProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1TranslationShapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InfinitaryRankProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InitialControlProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ProofHeightBoundProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1PositiveRelabelProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16PohlersBHProofV2

public section
namespace LogicLineages.PersistentMarking.Paper16ID1UniformIdentityProofV1

open FirstOrder Language
open LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators PositiveArithmeticSchemas ID1Completion.InternalCalculus
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryTranslationTargetsV1
open Paper16ID1TranslationShapeTargetsV1 Paper16ID1InfinitaryRankTargetsV1
open Paper16ID1ControlledDerivationTargetsV1 Paper16ID1FiniteBoundsTargetsV1
open Paper16ID1TautologyHeightTargetsV1 Paper16ID1SemanticCollapseTargetsV1
open Paper16ID1FiniteBoundsProofV1 Paper16ID1TautologyHeightProofV1
open Paper16ID1ControlledTranslationIdentityProofV1 Paper16ID1TranslationShapeProofV1
open Paper16ID1InfinitaryRankProofV1 Paper16ID1InitialControlProofV1
open Paper16ID1ProofHeightBoundProofV1 Paper16ID1PositiveRelabelProofV1 Paper16PohlersBHProofV2
open Ordinal
open scoped Ordinal

theorem translation_parameters_base {α : Type} {n : Nat} (phi : language.BoundedFormula α n)
    (v : α → Nat) (xs : Fin n → Nat) (sign : Bool) :
    parameters (translate largeStage v phi xs sign) ⊆ baseOperator ∅ := by
  rw [exact_TranslationParameters]
  split
  · intro a member
    have equal : a = largeStage := member
    subst a
    exact (exact_SourceInitialControl 0).omegaMember
  · exact Set.empty_subset _

theorem translation_cut_bound {α : Type} {n : Nat} (phi : language.BoundedFormula α n)
    (v : α → Nat) (xs : Fin n → Nat) (sign : Bool) :
    rank (translate largeStage v phi xs sign) < largeStage + ((formulaSize phi + 1 : Nat) : Ordinal.{0}) := by
  have below := exact_TranslationRank α n phi largeStage v xs sign
  rw [omega_multiply_large] at below
  exact below.trans_lt ((add_lt_add_iff_left largeStage).mpr (by exact_mod_cast Nat.lt_succ_self (formulaSize phi)))

theorem tautology_height_base {α : Type} {n : Nat} (phi : language.BoundedFormula α n) :
    tautologyHeight largeStage phi ∈ baseOperator ∅ := by
  have baseMember : tautologyBase largeStage phi ∈ baseOperator ∅ := by
    unfold tautologyBase
    split
    · exact base_arithmetic.omegaPower ∅ (largeStage + 1)
        (base_arithmetic.add ∅ largeStage (exact_SourceInitialControl 0).omegaMember 1
          (by simpa only [Nat.cast_one] using natural_member base_arithmetic ∅ 1))
    · exact base_arithmetic.zero ∅
  exact base_arithmetic.add ∅ _ baseMember _ (natural_member base_arithmetic ∅ (2 * formulaSize phi))

theorem tautology_height_below {α : Type} {n : Nat} (phi : language.BoundedFormula α n) :
    tautologyHeight largeStage phi < heightLimit := by
  have stageBelow : largeStage < epsilon (largeStage + 1) := by
    calc
      largeStage = epsilon largeStage := exact_EpsilonOmegaEquation.symm
      _ < epsilon (largeStage + 1) := (isNormal_veblen 1).strictMono (Order.lt_add_one_iff.mpr le_rfl)
  exact exact_TautologyBelowEpsilon (largeStage + 1) largeStage stageBelow α n phi

theorem uniform_identity {ι α : Type} {n : Nat} (B : Positive (Fin 1))
    (phi : language.BoundedFormula α n) (values : ι → α → Nat) (boundValues : ι → Fin n → Nat)
    (Gamma : ι → Set InfFormula)
    (positive : ∀ i, translate largeStage (values i) phi (boundValues i) true ∈ Gamma i)
    (negative : ∀ i, translate largeStage (values i) phi (boundValues i) false ∈ Gamma i) :
    UniformDerivable B Gamma := by
  refine ⟨0, tautologyHeight largeStage phi, tautology_height_below phi, tautology_height_base phi, ?_⟩
  intro i
  exact raise_cut_rank (exact_ControlledTranslationIdentity B baseOperator base_skolem base_arithmetic
    largeStage α n phi (values i) (boundValues i) (Gamma i) (positive i) (negative i)) zero_le

theorem uniform_closure_schema (B : Positive (Fin 1)) (α : Type) :
    UniformDerivable B (fun v : α → Nat =>
      {negativeClosure B largeStage,
        translate largeStage v (closureSchema (bodyWithParameters B α)) Fin.elim0 true}) := by
  apply uniform_identity B (closureSchema (bodyWithParameters B α)) id (fun _ => Fin.elim0)
  · intro v
    exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
  · intro v
    rw [exact_ClosureSchemaTranslation]
    exact Set.mem_insert _ _

#print axioms translation_cut_bound
#print axioms uniform_identity
#print axioms uniform_closure_schema

end LogicLineages.PersistentMarking.Paper16ID1UniformIdentityProofV1
