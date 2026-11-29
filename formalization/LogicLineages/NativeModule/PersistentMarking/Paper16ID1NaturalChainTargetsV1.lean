module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1FiniteSequentTargetsV1

/-! A genuine omega-rule proof of expanded-language natural induction. The
counterexample is explicit syntax; its link to the original successor-instance
schema is a separate exact syntactic obligation. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16ID1NaturalChainTargetsV1

open LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryTranslationTargetsV1
open Paper16ID1ControlledDerivationTargetsV1 Paper16ID1FiniteBoundsTargetsV1
open Paper16ID1TautologyHeightTargetsV1 Paper16ID1InfinitaryRankTargetsV1
open scoped Ordinal

noncomputable def instanceFormula {α : Type} (theta : Formula (α ⊕ Fin 1))
    (v : α → Nat) (n : Nat) (sign : Bool) : InfFormula :=
  translate largeStage (Sum.elim v ![n]) theta Fin.elim0 sign

noncomputable def counterexample {α : Type} (theta : Formula (α ⊕ Fin 1)) (v : α → Nat) : InfFormula :=
  .existential (fun n => .conjunction (instanceFormula theta v n true) (instanceFormula theta v (n + 1) false))

def NaturalChain : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (theta : Formula (α ⊕ Fin 1)) (v : α → Nat) (n : Nat),
    ControlledDerivation B baseOperator (largeStage + ((formulaSize theta + 1 : Nat) : Ordinal.{0}))
      (tautologyHeight largeStage theta + ((3 * n : Nat) : Ordinal.{0}))
      (insert (instanceFormula theta v n true) {instanceFormula theta v 0 false, counterexample theta v})

def NaturalChainUniform : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (theta : Formula (α ⊕ Fin 1)),
    UniformDerivable B (fun pair : (α → Nat) × Nat =>
      insert (instanceFormula theta pair.1 pair.2 true)
        {instanceFormula theta pair.1 0 false, counterexample theta pair.1})

end LogicLineages.PersistentMarking.Paper16ID1NaturalChainTargetsV1
