module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1TautologyHeightTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1TautologyHeightProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledIdentityStepProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1TranslationShapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InfinitaryTranslationProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledBaseProofV1

public section
namespace LogicLineages.PersistentMarking.Paper16ID1ControlledStageIdentityProofV1

open FirstOrder Language
open LogicLineages.OrdinalComparison.TerminationOrdering.PositiveArithmeticOperators
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryDecompositionTargetsV1
open Paper16ID1InfinitaryTranslationTargetsV1 Paper16ID1ControlledDerivationTargetsV1
open Paper16ID1ControlledArithmeticTargetsV1 Paper16ID1TautologyHeightTargetsV1
open Paper16ID1TautologyHeightProofV1 Paper16ID1ControlledIdentityStepProofV1
open Paper16ID1InfinitaryTranslationProofV1 Paper16ID1ControlledBaseProofV1
open scoped Ordinal

theorem controlled_literal_identity (B : Positive (Fin 1)) (H : OrdinalOperator)
    (arithmetic : ArithmeticHullLaws H) (b : Bool) (Gamma : Set InfFormula)
    (member : InfFormula.literal b ∈ Gamma) (dualMember : InfFormula.literal (!b) ∈ Gamma) :
    ControlledDerivation B H 0 0 Gamma := by
  cases b
  · exact .conjunction (.literal true) (arithmetic.zero _) dualMember rfl
      (fun i => nomatch i) (fun i => nomatch i) (fun i => nomatch i)
  · exact .conjunction (.literal true) (arithmetic.zero _) member rfl
      (fun i => nomatch i) (fun i => nomatch i) (fun i => nomatch i)

theorem controlled_stage_identity (B : Positive (Fin 1)) (H : OrdinalOperator)
    (laws : SkolemLaws H) (arithmetic : ArithmeticHullLaws H) (a : Ordinal.{0}) (n : Nat)
    (Gamma : Set InfFormula) (positive : InfFormula.member a n true ∈ Gamma)
    (negative : InfFormula.member a n false ∈ Gamma)
    (earlier : ∀ b : Ordinal.{0}, b < a → ∀ Delta : Set InfFormula,
      translate b ![n] B.formula Fin.elim0 true ∈ Delta →
      translate b ![n] B.formula Fin.elim0 false ∈ Delta →
      ControlledDerivation B H 0 (tautologyHeight b B.formula) Delta) :
    ControlledDerivation B H 0 (ω ^ (a + 1)) Gamma := by
  have aMem : a ∈ H (sequentParameters Gamma) :=
    laws.extensive _ ⟨.member a n false, negative, Set.mem_singleton a⟩
  have heightMem := arithmetic.omegaPower _ (a + 1)
    (arithmetic.add _ a aMem 1 (by simpa only [Nat.cast_one] using natural_member arithmetic _ 1))
  refine controlled_identity_step B H laws arithmetic (.member a n false) Gamma _ rfl negative positive
    heightMem (fun b => tautologyHeight b.val B.formula)
    (fun b => exact_StageBodyHeightStep (Fin 1) 0 B.formula a b.val b.property) ?_
  intro b
  have dualChild : dual (child B (.member a n false) b) = translate b.val ![n] B.formula Fin.elim0 true := by
    simpa only [child, Bool.not_false] using
      (exact_TranslationDual (Fin 1) 0 B.formula b.val ![n] Fin.elim0 false).symm
  rw [dualChild]
  exact earlier b.val b.property _ (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_insert _ _))

#print axioms controlled_literal_identity
#print axioms controlled_stage_identity

end LogicLineages.PersistentMarking.Paper16ID1ControlledStageIdentityProofV1
