module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1TranslationShapeTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InfinitaryRankTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledArithmeticTargetsV1

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16ID1TautologyHeightTargetsV1

open FirstOrder Language
open LogicLineages.OrdinalComparison.TerminationOrdering.PositiveArithmeticOperators
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryTranslationTargetsV1
open Paper16ID1TranslationShapeTargetsV1 Paper16ID1InfinitaryRankTargetsV1
open Paper16ID1ControlledDerivationTargetsV1 Paper16ID1ControlledArithmeticTargetsV1
open scoped Ordinal

noncomputable def tautologyBase (a : Ordinal.{0}) {α : Type} {n : Nat}
    (phi : language.BoundedFormula α n) : Ordinal.{0} := if hasPredicate phi then ω ^ (a + 1) else 0

noncomputable def tautologyHeight (a : Ordinal.{0}) {α : Type} {n : Nat}
    (phi : language.BoundedFormula α n) : Ordinal.{0} :=
  tautologyBase a phi + ((2 * formulaSize phi : Nat) : Ordinal.{0})

def TautologyHeightMember : Prop :=
  ∀ (H : OrdinalOperator), SkolemLaws H → ArithmeticHullLaws H →
    ∀ (α : Type) (n : Nat) (phi : language.BoundedFormula α n) (a : Ordinal.{0})
      (v : α → Nat) (xs : Fin n → Nat) (positive : Bool) (Gamma : Set InfFormula),
      translate a v phi xs positive ∈ Gamma → tautologyHeight a phi ∈ H (sequentParameters Gamma)

def StageBodyHeightStep : Prop :=
  ∀ (α : Type) (n : Nat) (phi : language.BoundedFormula α n) (a b : Ordinal.{0}),
    b < a → tautologyHeight b phi + 1 < ω ^ (a + 1)

def ControlledTranslationIdentity : Prop :=
  ∀ (B : Positive (Fin 1)) (H : OrdinalOperator), SkolemLaws H → ArithmeticHullLaws H →
    ∀ (a : Ordinal.{0}) (α : Type) (n : Nat) (phi : language.BoundedFormula α n)
      (v : α → Nat) (xs : Fin n → Nat) (Gamma : Set InfFormula),
      translate a v phi xs true ∈ Gamma → translate a v phi xs false ∈ Gamma →
      ControlledDerivation B H 0 (tautologyHeight a phi) Gamma

end LogicLineages.PersistentMarking.Paper16ID1TautologyHeightTargetsV1
