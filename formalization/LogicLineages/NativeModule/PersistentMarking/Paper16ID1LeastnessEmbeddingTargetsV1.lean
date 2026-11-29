module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1FiniteSequentTargetsV1

/-! The remaining finite embedding obligation. This is the original leastness
schema for the one fixed positive body and arbitrary expanded-language invariant.
It supplies no norm theorem, closure oracle or semantic derivation rule. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16ID1LeastnessEmbeddingTargetsV1

open LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators PositiveArithmeticSchemas ID1Completion.InternalCalculus
open Paper16ID1InfinitaryTranslationTargetsV1 Paper16ID1FiniteBoundsTargetsV1 Paper16ID1FiniteSequentTargetsV1

def LeastnessEmbedding : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (theta : Formula (α ⊕ Fin 1)),
    UniformDerivable B (fun v : α → Nat =>
      {translate largeStage v (leastnessSchema (bodyWithParameters B α) theta) Fin.elim0 true})

def FiniteEmbeddingFromLeastness : Prop := LeastnessEmbedding → UniformFiniteEmbedding

end LogicLineages.PersistentMarking.Paper16ID1LeastnessEmbeddingTargetsV1
