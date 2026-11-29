module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1BoundedLogicalTargetsV1

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16ID1BoundedSoundnessTargetsV1

open LogicLineages.OrdinalComparison.TerminationOrdering.PositiveArithmeticOperators
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1ControlledDerivationTargetsV1
open Paper16ID1BoundedTruthTargetsV1 Paper16ID1InitialControlTargetsV1

def FragmentSequent (Omega : Ordinal.{0}) (Gamma : Set InfFormula) : Prop :=
  ∀ p ∈ Gamma, OmegaFragment Omega p

def ClosedSequent (H : OrdinalOperator) (Gamma : Set InfFormula) : Prop := sequentParameters Gamma ⊆ H ∅

def CappedSequentTruth (B : Positive (Fin 1)) (Omega theta : Ordinal.{0}) (Gamma : Set InfFormula) : Prop :=
  ∃ p ∈ Gamma, cappedTruth B Omega theta p

def BoundedSoundness : Prop :=
  ∀ (B : Positive (Fin 1)) (H : OrdinalOperator) (Omega theta : Ordinal.{0}),
    SkolemLaws H → InitialHullControl H Omega theta →
      ∀ (alpha : Ordinal.{0}) (Gamma : Set InfFormula), ControlledDerivation B H Omega alpha Gamma →
        FragmentSequent Omega Gamma → ClosedSequent H Gamma → CappedSequentTruth B Omega theta Gamma

def SourceStageExtraction : Prop :=
  ∀ (B : Positive (Fin 1)) (a alpha : Ordinal.{0}) (n : Nat),
    ControlledDerivation B (Paper16PohlersOperatorTargetsV1.sourceOperator (Ordinal.omega 1) a)
      (Ordinal.omega 1) alpha {InfFormula.member (Ordinal.omega 1) n true} →
      belowStage B (Paper16PohlersHullTargetsV1.sourceCollapse (Ordinal.omega 1) a) n

end LogicLineages.PersistentMarking.Paper16ID1BoundedSoundnessTargetsV1
