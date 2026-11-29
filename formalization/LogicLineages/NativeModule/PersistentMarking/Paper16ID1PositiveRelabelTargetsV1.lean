module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1FiniteSyntaxTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1SemanticCollapseTargetsV1

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16ID1PositiveRelabelTargetsV1

open FirstOrder Language
open LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators PositiveArithmeticSchemas ID1Completion.InternalCalculus
open Paper16ID1InfinitaryTranslationTargetsV1 Paper16ID1SemanticCollapseTargetsV1

def PositiveTranslationRelabel : Prop :=
  ∀ (α β : Type) (B : Positive α) (f : α → β) (a : Ordinal.{0}) (v : β → Nat) (sign : Bool),
    translate a v (PositiveArithmeticTransforms.relabel f B).formula Fin.elim0 sign =
      translate a (v ∘ f) B.formula Fin.elim0 sign

def ClosureSchemaTranslation : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (a : Ordinal.{0}) (v : α → Nat),
    translate a v (closureSchema (bodyWithParameters B α)) Fin.elim0 false = negativeClosure B a

end LogicLineages.PersistentMarking.Paper16ID1PositiveRelabelTargetsV1
