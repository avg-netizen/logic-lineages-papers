module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InfinitaryDecompositionTargetsV1

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16ID1InfinitaryDualTargetsV1

open LogicLineages.OrdinalComparison.TerminationOrdering.PositiveArithmeticOperators
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryDecompositionTargetsV1

def dualIndex (p : InfFormula) : Index (dual p) ≃ Index p := by
  cases p <;> exact Equiv.refl _

def DualConjunctive : Prop := ∀ p, conjunctive (dual p) = !(conjunctive p)

def DualChild : Prop := ∀ (B : Positive (Fin 1)) (p : InfFormula) (i : Index p),
  child B (dual p) ((dualIndex p).symm i) = dual (child B p i)

end LogicLineages.PersistentMarking.Paper16ID1InfinitaryDualTargetsV1
