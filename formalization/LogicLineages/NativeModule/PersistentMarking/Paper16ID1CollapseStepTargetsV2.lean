module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1SemanticCollapseTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1CollapseIndexTargetsV1

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16ID1CollapseStepTargetsV2

open LogicLineages.OrdinalComparison.TerminationOrdering.PositiveArithmeticOperators
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryTranslationTargetsV1
open Paper16ID1ControlledDerivationTargetsV1 Paper16ID1BoundedSoundnessTargetsV1
open Paper16ID1SemanticCollapseTargetsV1 Paper16ID1CollapseIndexTargetsV1
open Paper16PohlersOperatorTargetsV1 Paper16PohlersHullTargetsV1

noncomputable abbrev Omega : Ordinal.{0} := Ordinal.omega 1
abbrev H (g : Ordinal.{0}) : OrdinalOperator := sourceOperator Omega g
noncomputable def cap (g beta : Ordinal.{0}) : Ordinal.{0} := sourceCollapse Omega (collapseIndex g beta)

noncomputable def closurePair (B : Positive (Fin 1)) (n : Nat) : InfFormula :=
  .conjunction (translate Omega ![n] B.formula Fin.elim0 true) (.member Omega n false)

def CollapseAt (B : Positive (Fin 1)) (beta : Ordinal.{0}) : Prop :=
  ∀ (g : Ordinal.{0}) (Gamma : Set InfFormula), g ∈ H g ∅ →
    FragmentSequent Omega Gamma → ClosedSequent (H g) Gamma →
    ControlledDerivation B (H g) Omega beta (insert (negativeClosure B Omega) Gamma) →
      CappedSequentTruth B Omega (cap g beta) Gamma

def CriticalClosureStep : Prop :=
  ∀ (B : Positive (Fin 1)) (beta b0 : Ordinal.{0}), b0 < beta → CollapseAt B b0 →
    ∀ (g : Ordinal.{0}) (Gamma : Set InfFormula) (n : Nat), g ∈ H g ∅ →
      FragmentSequent Omega Gamma → ClosedSequent (H g) Gamma →
      ControlledDerivation B (H g) Omega b0
        (insert (closurePair B n) (insert (negativeClosure B Omega) Gamma)) →
      CappedSequentTruth B Omega (cap g beta) Gamma

end LogicLineages.PersistentMarking.Paper16ID1CollapseStepTargetsV2
