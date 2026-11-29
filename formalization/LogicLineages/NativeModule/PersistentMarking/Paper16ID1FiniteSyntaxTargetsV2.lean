module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1TranslationRelabelTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1TranslationSubstitutionTargetsV1

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16ID1FiniteSyntaxTargetsV2

open FirstOrder Language
open LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators SourceComputabilityFormulaSupportProof ID1Completion.InternalCalculus
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryTranslationTargetsV1

def FormulaTranslationRelabel : Prop :=
  ∀ (α β : Type) (phi : Formula α) (f : α → β) (a : Ordinal.{0}) (v : β → Nat) (positive : Bool),
    translate a v (phi.relabel f) Fin.elim0 positive =
      translate a (v ∘ f) phi Fin.elim0 positive

def AllOneTranslation : Prop :=
  ∀ (α : Type) (phi : Formula (α ⊕ Fin 1)) (a : Ordinal.{0}) (v : α → Nat) (positive : Bool),
    translate a v (allOne phi) Fin.elim0 positive =
      if positive then .universal (fun m => translate a (Sum.elim v ![m]) phi Fin.elim0 true)
      else .existential (fun m => translate a (Sum.elim v ![m]) phi Fin.elim0 false)

def InstantiateTranslation : Prop :=
  ∀ (α : Type) (phi : Formula (α ⊕ Fin 1)) (t : language.Term α)
    (a : Ordinal.{0}) (v : α → Nat) (positive : Bool),
    translate a v (instantiate phi t) Fin.elim0 positive =
      translate a (Sum.elim v ![termValue t v]) phi Fin.elim0 positive

end LogicLineages.PersistentMarking.Paper16ID1FiniteSyntaxTargetsV2
