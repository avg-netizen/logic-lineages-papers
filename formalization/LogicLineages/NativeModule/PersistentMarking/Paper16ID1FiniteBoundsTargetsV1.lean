module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1NormAssemblyTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1TautologyHeightTargetsV1

/-! Uniform finite-embedding bookkeeping. A family has one cut bound and one
height before quantification over valuations; pointwise existential bounds do
not suffice for the universal inference. No finite derivation is asserted here. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16ID1FiniteBoundsTargetsV1

open LogicLineages.OrdinalComparison.TerminationOrdering.PositiveArithmeticOperators
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1ControlledDerivationTargetsV1
open Paper16PohlersOperatorTargetsV1

noncomputable def largeStage : Ordinal.{0} := Ordinal.omega 1
noncomputable def heightLimit : Ordinal.{0} := Ordinal.epsilon (largeStage + 1)
noncomputable def baseOperator : OrdinalOperator := sourceOperator largeStage 0

def UniformDerivable {ι : Type} (B : Positive (Fin 1)) (Gamma : ι → Set InfFormula) : Prop :=
  ∃ (k : Nat) (height : Ordinal.{0}), height < heightLimit ∧ height ∈ baseOperator ∅ ∧
    ∀ i, ControlledDerivation B baseOperator (largeStage + (k : Ordinal.{0})) height (Gamma i)

end LogicLineages.PersistentMarking.Paper16ID1FiniteBoundsTargetsV1
