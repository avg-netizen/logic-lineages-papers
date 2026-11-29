module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1PositiveRelabelTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1SymbolRelabelProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1FiniteSyntaxProofV1

public section
namespace LogicLineages.PersistentMarking.Paper16ID1PositiveRelabelProofV1

open FirstOrder Language
open LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators PositiveArithmeticSchemas SourceComputabilityFormulaSupportProof
open ID1Completion.InternalCalculus
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryTranslationTargetsV1
open Paper16ID1PositiveRelabelTargetsV1 Paper16ID1SemanticCollapseTargetsV1
open Paper16ID1SymbolRelabelProofV1 Paper16ID1FiniteSyntaxProofV1

theorem translate_predicate {α : Type} (t : OrdinaryArithmetic.Term α)
    (a : Ordinal.{0}) (v : α → Nat) (sign : Bool) :
    translate a v (Positive.predicate t).formula Fin.elim0 sign =
      .member a (termValue (arithmeticEmbedding.onTerm t) v) sign := by
  letI := naturalStructure (fun _ => False)
  simp only [Positive.formula, Relations.formula₁, Relations.formula, Relations.boundedFormula,
    translate, termValue, FirstOrder.Language.Term.realize_relabel]
  rfl

theorem exact_PositiveTranslationRelabel : PositiveTranslationRelabel := by
  intro alpha B
  induction B with
  | arithmetic phi =>
    intro beta f a v sign
    change translate a v (arithmeticEmbedding.onFormula (phi.relabel f)) _ sign = _
    rw [symbols_formula_relabel]
    exact exact_FormulaTranslationRelabel _ _ _ f a v sign
  | predicate t =>
    intro beta f a v sign
    change translate a v (Positive.predicate (t.relabel f)).formula _ sign = _
    rw [translate_predicate, translate_predicate, symbols_term_relabel]
    letI := naturalStructure (fun _ => False)
    simp only [termValue, FirstOrder.Language.Term.realize_relabel]
  | conj p q ihp ihq =>
    intro beta f a v sign
    change translate a v
      (((PositiveArithmeticTransforms.relabel f p).formula.imp
        (PositiveArithmeticTransforms.relabel f q).formula.not).not) _ sign =
      translate a (v ∘ f) ((p.formula.imp q.formula.not).not) _ sign
    cases sign <;> simp only [BoundedFormula.not, translate, ihp, ihq]
  | guarded guard p ih =>
    intro beta f a v sign
    change translate a v ((arithmeticEmbedding.onFormula (guard.relabel f)).imp
      (PositiveArithmeticTransforms.relabel f p).formula) _ sign = _
    rw [symbols_formula_relabel]
    cases sign <;> simp only [translate, exact_FormulaTranslationRelabel, ih]
  | all p ih =>
    intro beta f a v sign
    change translate a v (allOne (PositiveArithmeticTransforms.relabel (Sum.map f id) p).formula) _ sign =
      translate a (v ∘ f) (allOne p.formula) _ sign
    rw [exact_AllOneTranslation, exact_AllOneTranslation]
    cases sign <;> simp only [Bool.false_eq_true, if_false, if_true] <;> congr 1 <;> funext m <;>
      rw [ih] <;> congr 1 <;> funext x <;> cases x <;> rfl

theorem exact_ClosureSchemaTranslation : ClosureSchemaTranslation := by
  intro B alpha a v
  unfold closureSchema
  rw [exact_AllOneTranslation]
  simp only [Bool.false_eq_true, if_false]
  unfold negativeClosure
  congr 1
  funext n
  change InfFormula.conjunction
      (translate a (Sum.elim v ![n]) (bodyWithParameters B alpha).formula Fin.elim0 true)
      (translate a (Sum.elim v ![n]) predicateAtObject Fin.elim0 false) = _
  congr 1
  · exact exact_PositiveTranslationRelabel _ _ B Sum.inr a (Sum.elim v ![n]) true
  · exact translate_predicate (.var (.inr (0 : Fin 1))) a (Sum.elim v ![n]) false

#print axioms exact_PositiveTranslationRelabel
#print axioms exact_ClosureSchemaTranslation

end LogicLineages.PersistentMarking.Paper16ID1PositiveRelabelProofV1
