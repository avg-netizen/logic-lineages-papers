module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1PositiveFragmentTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1BoundedSoundnessTargetsV1

/-! Frozen remaining ID1 analysis targets. Neither proposition below is proved
by this file. The canonical closure formula is an explicit sequent assumption,
not an additional rule or axiom of controlled derivability. Its connection to
the unchanged finite closure schema is part of the embedding obligation. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16ID1SemanticCollapseTargetsV1

open LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators SourceComputabilityFormulaSupportProof ID1Completion.InternalCalculus
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryTranslationTargetsV1
open Paper16ID1ControlledDerivationTargetsV1 Paper16ID1BoundedSoundnessTargetsV1
open Paper16PohlersOperatorTargetsV1 Paper16PohlersHullTargetsV1
open scoped Ordinal

def negativeClosure (B : Positive (Fin 1)) (Omega : Ordinal.{0}) : InfFormula :=
  .existential (fun n => .conjunction (translate Omega ![n] B.formula Fin.elim0 true) (.member Omega n false))

def RelativeSemanticCollapse : Prop :=
  ∀ (B : Positive (Fin 1)) (g beta : Ordinal.{0}) (Gamma : Set InfFormula),
    g ∈ sourceOperator (Ordinal.omega 1) g ∅ →
    FragmentSequent (Ordinal.omega 1) Gamma → ClosedSequent (sourceOperator (Ordinal.omega 1) g) Gamma →
    ControlledDerivation B (sourceOperator (Ordinal.omega 1) g) (Ordinal.omega 1) beta
      (insert (negativeClosure B (Ordinal.omega 1)) Gamma) →
    CappedSequentTruth B (Ordinal.omega 1) (sourceCollapse (Ordinal.omega 1) (g + ω ^ beta)) Gamma

def FiniteAtomEmbedding : Prop :=
  ∀ (B : Positive (Fin 1)) (n : Nat),
    Nonempty (Derivation B [] (Positive.predicate (α := Empty) (numeral n)).formula) →
    ∃ (k : Nat) (beta : Ordinal.{0}), beta < Ordinal.epsilon (Ordinal.omega 1 + 1) ∧
      ControlledDerivation B (sourceOperator (Ordinal.omega 1) 0) (Ordinal.omega 1 + (k : Ordinal.{0})) beta
        {negativeClosure B (Ordinal.omega 1), InfFormula.member (Ordinal.omega 1) n true}

end LogicLineages.PersistentMarking.Paper16ID1SemanticCollapseTargetsV1
