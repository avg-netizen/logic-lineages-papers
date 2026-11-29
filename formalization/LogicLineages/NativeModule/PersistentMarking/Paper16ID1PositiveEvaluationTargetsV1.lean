module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1LeastnessEmbeddingTargetsV1

/-! A formula-valued interpretation of the unchanged positive grammar. The
conjunction encoding is the exact original first-order encoding. Pure arithmetic
uses the stage-independent zero translation, never a compound truth axiom. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16ID1PositiveEvaluationTargetsV1

open LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators PositiveArithmeticPredicateSubstitution ID1Completion.InternalCalculus
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryTranslationTargetsV1
open Paper16ID1InfinitaryRankTargetsV1 Paper16ID1FiniteBoundsTargetsV1

def encodedConjunction (p q : InfFormula) : InfFormula :=
  .disjunction (.conjunction p (.conjunction q (.literal true))) (.literal false)

noncomputable def positiveValue (P : Nat → InfFormula) : {α : Type} → (α → Nat) → Positive α → InfFormula
  | _, v, .arithmetic phi => translate 0 v (arithmeticEmbedding.onFormula phi) Fin.elim0 true
  | _, v, .predicate t => P (termValue (arithmeticEmbedding.onTerm t) v)
  | _, v, .conj p q => encodedConjunction (positiveValue P v p) (positiveValue P v q)
  | _, v, .guarded guard p => .disjunction
      (translate 0 v (arithmeticEmbedding.onFormula guard) Fin.elim0 false) (positiveValue P v p)
  | _, v, .all p => .universal (fun n => positiveValue P (Sum.elim v ![n]) p)

def positiveHeight : {α : Type} → Positive α → Nat
  | _, .arithmetic phi => 2 * formulaSize (arithmeticEmbedding.onFormula phi)
  | _, .predicate _ => 0
  | _, .conj p q => max (positiveHeight p) (positiveHeight q) + 6
  | _, .guarded guard p => max (2 * formulaSize (arithmeticEmbedding.onFormula guard)) (positiveHeight p) + 3
  | _, .all p => positiveHeight p + 2

def PositiveStageEvaluation : Prop :=
  ∀ (α : Type) (B : Positive α) (a : Ordinal.{0}) (v : α → Nat),
    positiveValue (fun n => InfFormula.member a n true) v B = translate a v B.formula Fin.elim0 true

def PositivePredicateEvaluation : Prop :=
  ∀ (α : Type) (B : Positive α) (theta : Formula (α ⊕ Fin 1)) (v : α → Nat),
    translate largeStage v (substitutePredicate B theta) Fin.elim0 true =
      positiveValue (fun n => translate largeStage (Sum.elim v ![n]) theta Fin.elim0 true) v B

end LogicLineages.PersistentMarking.Paper16ID1PositiveEvaluationTargetsV1
