module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1PositiveOccurrenceTargetsV1

/-! Concrete formulas for the original leastness schema. The source operator
and finite cut rank remain fixed throughout the transfinite induction. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16ID1LeastnessSequentTargetsV1

open LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryTranslationTargetsV1
open Paper16ID1ControlledDerivationTargetsV1 Paper16ID1FiniteBoundsTargetsV1
open Paper16ID1TautologyHeightTargetsV1 Paper16ID1InfinitaryRankTargetsV1
open scoped Ordinal

noncomputable def invariantAt {α : Type} (theta : Formula (α ⊕ Fin 1)) (v : α → Nat) (n : Nat) : InfFormula :=
  translate largeStage (Sum.elim v ![n]) theta Fin.elim0 true

noncomputable def replacedAt (B : Positive (Fin 1)) {α : Type} (theta : Formula (α ⊕ Fin 1))
    (v : α → Nat) (n : Nat) : InfFormula :=
  translate largeStage (Sum.elim v ![n]) (replacedBody B theta) Fin.elim0 true

noncomputable def invariantCounterexample (B : Positive (Fin 1)) {α : Type}
    (theta : Formula (α ⊕ Fin 1)) (v : α → Nat) : InfFormula :=
  .existential (fun n => .conjunction (replacedAt B theta v n) (dual (invariantAt theta v n)))

noncomputable def leastnessBaseHeight (B : Positive (Fin 1)) {α : Type} (theta : Formula (α ⊕ Fin 1)) : Ordinal.{0} :=
  max (tautologyHeight largeStage theta) (tautologyHeight largeStage (replacedBody B theta))

noncomputable def leastnessHeight (B : Positive (Fin 1)) {α : Type}
    (theta : Formula (α ⊕ Fin 1)) (a : Ordinal.{0}) : Ordinal.{0} := leastnessBaseHeight B theta + ω ^ (a + 1)

noncomputable def leastnessRank (B : Positive (Fin 1)) {α : Type} (theta : Formula (α ⊕ Fin 1)) : Ordinal.{0} :=
  largeStage + ((formulaSize (replacedBody B theta) + 1 : Nat) : Ordinal.{0})

def LeastnessStageSequent : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (theta : Formula (α ⊕ Fin 1)) (a : Ordinal.{0}), a ≤ largeStage →
    ∀ (v : α → Nat) (n : Nat),
      ControlledDerivation B baseOperator (leastnessRank B theta) (leastnessHeight B theta a)
        (insert (.member a n false) (insert (invariantAt theta v n) {invariantCounterexample B theta v}))

end LogicLineages.PersistentMarking.Paper16ID1LeastnessSequentTargetsV1
