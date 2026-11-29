module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1TranslationShapeTargetsV1

/-! Bounded truth for the Omega-type fragment used in the collapse argument.
Only the distinguished large stage bound is capped; smaller displayed stages
retain their original meaning. This defines no new derivation rule. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16ID1BoundedTruthTargetsV1

open FirstOrder Language
open LogicLineages.OrdinalComparison.TerminationOrdering.PositiveArithmeticOperators
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryTranslationTargetsV1
open Paper16ID1ControlledDerivationTargetsV1 Paper16ID1TranslationShapeTargetsV1

def cappedTruth (B : Positive (Fin 1)) (Omega theta : Ordinal.{0}) : InfFormula → Prop
  | .literal b => b = true
  | .member a n positive =>
      if positive then belowStage B (if a = Omega then theta else a) n
      else ¬ belowStage B (if a = Omega then theta else a) n
  | .conjunction p q => cappedTruth B Omega theta p ∧ cappedTruth B Omega theta q
  | .disjunction p q => cappedTruth B Omega theta p ∨ cappedTruth B Omega theta q
  | .universal f => ∀ n, cappedTruth B Omega theta (f n)
  | .existential f => ∃ n, cappedTruth B Omega theta (f n)

def OmegaFragment (Omega : Ordinal.{0}) : InfFormula → Prop
  | .literal _ => True
  | .member a _ positive => if positive then a ≤ Omega else a < Omega
  | .conjunction p q => OmegaFragment Omega p ∧ OmegaFragment Omega q
  | .disjunction p q => OmegaFragment Omega p ∧ OmegaFragment Omega q
  | .universal f => ∀ n, OmegaFragment Omega (f n)
  | .existential f => ∀ n, OmegaFragment Omega (f n)

def ParameterRankBound : Prop := ∀ (p : InfFormula) (a : Ordinal.{0}), a ∈ parameters p → a ≤ rank p

def CappedDualTruth : Prop := ∀ (B : Positive (Fin 1)) (Omega theta : Ordinal.{0}) (p : InfFormula),
  cappedTruth B Omega theta (dual p) ↔ ¬ cappedTruth B Omega theta p

def CappedAgreement : Prop := ∀ (B : Positive (Fin 1)) (Omega theta : Ordinal.{0}) (p : InfFormula),
  Omega ∉ parameters p → (cappedTruth B Omega theta p ↔ truth B p)

def PredicateFreeTranslation : Prop :=
  ∀ (α : Type) (n : Nat) (phi : language.BoundedFormula α n), hasPredicate phi = false →
    ∀ (a b : Ordinal.{0}) (v : α → Nat) (xs : Fin n → Nat) (positive : Bool),
      translate a v phi xs positive = translate b v phi xs positive

end LogicLineages.PersistentMarking.Paper16ID1BoundedTruthTargetsV1
