module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1PositiveEvaluationTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1BoundedTruthBaseProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ArithmeticTruthProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1PositiveRelabelProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1FiniteSyntaxProofV1

public section
namespace LogicLineages.PersistentMarking.Paper16ID1PositiveStageEvaluationProofV1

open FirstOrder Language
open LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators SourceComputabilityFormulaSupportProof
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryTranslationTargetsV1
open Paper16ID1PositiveEvaluationTargetsV1 Paper16ID1BoundedTruthBaseProofV1
open Paper16ID1ArithmeticTruthProofV1 Paper16ID1PositiveRelabelProofV1 Paper16ID1FiniteSyntaxProofV1

theorem arithmetic_translation {α : Type} (phi : OrdinaryArithmetic.Formula α)
    (a b : Ordinal.{0}) (v : α → Nat) (sign : Bool) :
    translate a v (arithmeticEmbedding.onFormula phi) Fin.elim0 sign =
      translate b v (arithmeticEmbedding.onFormula phi) Fin.elim0 sign :=
  exact_PredicateFreeTranslation α 0 (arithmeticEmbedding.onFormula phi) (arithmetic_hasPredicate phi) a b v Fin.elim0 sign

theorem translate_conjunction {α : Type} (phi psi : language.Formula α)
    (a : Ordinal.{0}) (v : α → Nat) :
    translate a v (phi ⊓ psi) Fin.elim0 true =
      encodedConjunction (translate a v phi Fin.elim0 true) (translate a v psi Fin.elim0 true) := rfl

theorem exact_PositiveStageEvaluation : PositiveStageEvaluation := by
  intro alpha B
  induction B with
  | arithmetic phi => intro a v; exact arithmetic_translation phi 0 a v true
  | predicate t => intro a v; exact (translate_predicate t a v true).symm
  | conj p q ihp ihq =>
    intro a v
    change encodedConjunction (positiveValue _ v p) (positiveValue _ v q) =
      translate a v (p.formula ⊓ q.formula) Fin.elim0 true
    rw [translate_conjunction, ihp, ihq]
  | guarded guard p ih =>
    intro a v
    change InfFormula.disjunction (translate 0 v (arithmeticEmbedding.onFormula guard) Fin.elim0 false)
      (positiveValue _ v p) = .disjunction (translate a v (arithmeticEmbedding.onFormula guard) Fin.elim0 false)
        (translate a v p.formula Fin.elim0 true)
    rw [arithmetic_translation guard 0 a v false, ih]
  | all p ih =>
    intro a v
    change InfFormula.universal (fun n => positiveValue _ (Sum.elim v ![n]) p) =
      translate a v (allOne p.formula) Fin.elim0 true
    rw [exact_AllOneTranslation]
    congr 1
    funext n
    exact ih a (Sum.elim v ![n])

#print axioms exact_PositiveStageEvaluation

end LogicLineages.PersistentMarking.Paper16ID1PositiveStageEvaluationProofV1
