module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InfinitaryRankTargetsV1

/-! Uniform infinitary decomposition, including actual stage unfolding.
Negative stage atoms have all earlier ordinal stages as premises; these are
not replaced by a countable search or assumed accessible. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16ID1InfinitaryDecompositionTargetsV1

open LogicLineages.OrdinalComparison.TerminationOrdering.PositiveArithmeticOperators
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryTranslationTargetsV1

def Index : InfFormula → Type 1
  | .literal _ => PEmpty
  | .member a _ _ => {b : Ordinal.{0} // b < a}
  | .conjunction _ _ => ULift Bool
  | .disjunction _ _ => ULift Bool
  | .universal _ => ULift Nat
  | .existential _ => ULift Nat

def conjunctive : InfFormula → Bool
  | .literal value => value
  | .member _ _ positive => !positive
  | .conjunction _ _ => true
  | .disjunction _ _ => false
  | .universal _ => true
  | .existential _ => false

def child (B : Positive (Fin 1)) : (p : InfFormula) → Index p → InfFormula
  | .literal _, i => nomatch i
  | .member _ n positive, b => translate b.val ![n] B.formula Fin.elim0 positive
  | .conjunction p q, i => if i.down then p else q
  | .disjunction p q, i => if i.down then p else q
  | .universal f, i => f i.down
  | .existential f, i => f i.down

def TruthDecomposition : Prop :=
  ∀ (B : Positive (Fin 1)) (p : InfFormula), truth B p ↔
    if conjunctive p then ∀ i : Index p, truth B (child B p i)
    else ∃ i : Index p, truth B (child B p i)

def StrictChildRank : Prop :=
  ∀ (B : Positive (Fin 1)) (p : InfFormula) (i : Index p), rank (child B p i) < rank p

end LogicLineages.PersistentMarking.Paper16ID1InfinitaryDecompositionTargetsV1
