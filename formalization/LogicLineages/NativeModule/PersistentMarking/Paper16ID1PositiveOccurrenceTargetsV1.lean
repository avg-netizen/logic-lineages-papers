module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1PositiveEvaluationTargetsV1

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16ID1PositiveOccurrenceTargetsV1

open LogicLineages.OrdinalComparison.TerminationOrdering.PositiveArithmeticOperators

def positivePredicate : {α : Type} → Positive α → Bool
  | _, .arithmetic _ => false
  | _, .predicate _ => true
  | _, .conj p q => positivePredicate p || positivePredicate q
  | _, .guarded _ p => positivePredicate p
  | _, .all p => positivePredicate p

end LogicLineages.PersistentMarking.Paper16ID1PositiveOccurrenceTargetsV1
