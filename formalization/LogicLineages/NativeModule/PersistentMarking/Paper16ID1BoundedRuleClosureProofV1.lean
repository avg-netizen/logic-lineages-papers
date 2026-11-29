module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InitialControlTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InfinitaryDecompositionTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1TranslationShapeProofV1

public section
namespace LogicLineages.PersistentMarking.Paper16ID1BoundedRuleClosureProofV1

open LogicLineages.OrdinalComparison.TerminationOrdering.PositiveArithmeticOperators
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryDecompositionTargetsV1
open Paper16ID1InfinitaryTranslationTargetsV1 Paper16ID1ControlledDerivationTargetsV1
open Paper16ID1BoundedTruthTargetsV1 Paper16ID1InitialControlTargetsV1
open Paper16ID1TranslationShapeProofV1

theorem closed_conjunction_child (B : Positive (Fin 1)) (H : OrdinalOperator) (Omega theta : Ordinal.{0})
    (control : InitialHullControl H Omega theta) (p : InfFormula) (fragment : OmegaFragment Omega p)
    (conj : conjunctive p = true) (closed : parameters p ⊆ H ∅) (i : Index p) :
    parameters (child B p i) ⊆ H ∅ := by
  cases p with
  | literal b => exact nomatch i
  | member a n positive =>
    cases positive
    · have aSmall : a < Omega := fragment
      have aIn : a ∈ H ∅ := closed (Set.mem_singleton _)
      have bSmall : i.val < Omega := i.property.trans aSmall
      have bBelow : i.val < theta := i.property.trans ((control.initial a aSmall).mp aIn)
      change parameters (translate i.val ![n] B.formula Fin.elim0 false) ⊆ H ∅
      rw [exact_TranslationParameters]
      split
      · intro b member
        have equal : b = i.val := member
        subst b
        exact (control.initial i.val bSmall).mpr bBelow
      · exact Set.empty_subset _
    · cases conj
  | conjunction p q =>
    rcases i with ⟨b⟩
    cases b
    · exact fun _ ha => closed (Or.inr ha)
    · exact fun _ ha => closed (Or.inl ha)
  | disjunction p q => cases conj
  | universal f => exact fun _ ha => closed ⟨i.down, ha⟩
  | existential f => cases conj

#print axioms closed_conjunction_child

end LogicLineages.PersistentMarking.Paper16ID1BoundedRuleClosureProofV1
