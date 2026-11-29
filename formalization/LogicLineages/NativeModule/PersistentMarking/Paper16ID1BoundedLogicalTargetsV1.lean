module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InitialControlTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InfinitaryDecompositionTargetsV1

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16ID1BoundedLogicalTargetsV1

open LogicLineages.OrdinalComparison.TerminationOrdering.PositiveArithmeticOperators
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryDecompositionTargetsV1
open Paper16ID1ControlledDerivationTargetsV1 Paper16ID1BoundedTruthTargetsV1
open Paper16ID1InitialControlTargetsV1

def CappedConjunction : Prop :=
  ∀ (B : Positive (Fin 1)) (Omega theta : Ordinal.{0}) (p : InfFormula),
    OmegaFragment Omega p → conjunctive p = true →
      (∀ i : Index p, cappedTruth B Omega theta (child B p i)) → cappedTruth B Omega theta p

def CappedDisjunction : Prop :=
  ∀ (B : Positive (Fin 1)) (H : OrdinalOperator) (Omega theta : Ordinal.{0}),
    InitialHullControl H Omega theta → ∀ p : InfFormula, OmegaFragment Omega p →
      conjunctive p = false → ∀ i : Index p,
        parameters (child B p i) ⊆ H ∅ →
        cappedTruth B Omega theta (child B p i) → cappedTruth B Omega theta p

end LogicLineages.PersistentMarking.Paper16ID1BoundedLogicalTargetsV1
