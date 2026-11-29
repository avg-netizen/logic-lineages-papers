module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InfinitaryDualTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InfinitaryTranslationProofV1

public section
namespace LogicLineages.PersistentMarking.Paper16ID1InfinitaryDualProofV1

open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryDecompositionTargetsV1
open Paper16ID1InfinitaryDualTargetsV1 Paper16ID1InfinitaryTranslationProofV1

theorem exact_DualConjunctive : DualConjunctive := by
  intro p
  cases p with
  | literal b => rfl
  | member a n positive => cases positive <;> rfl
  | conjunction p q => rfl
  | disjunction p q => rfl
  | universal f => rfl
  | existential f => rfl

theorem exact_DualChild : DualChild := by
  intro B p i
  cases p with
  | literal b => exact nomatch i
  | member a n positive =>
    exact exact_TranslationDual (Fin 1) 0 B.formula i.val ![n] Fin.elim0 positive
  | conjunction p q => rcases i with ⟨b⟩; cases b <;> rfl
  | disjunction p q => rcases i with ⟨b⟩; cases b <;> rfl
  | universal f => rfl
  | existential f => rfl

#print axioms exact_DualConjunctive
#print axioms exact_DualChild

end LogicLineages.PersistentMarking.Paper16ID1InfinitaryDualProofV1
