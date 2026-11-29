module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledDerivationTargetsV1

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16ID1ControlledArithmeticTargetsV1

open Paper16ID1ControlledDerivationTargetsV1
open scoped Ordinal

structure ArithmeticHullLaws (H : OrdinalOperator) : Prop where
  zero : ∀ X, 0 ∈ H X
  add : ∀ X a, a ∈ H X → ∀ b, b ∈ H X → a + b ∈ H X
  omegaPower : ∀ X a, a ∈ H X → ω ^ a ∈ H X

def SourceOperatorArithmetic : Prop := ∀ Omega a : Ordinal.{0},
  ArithmeticHullLaws (Paper16PohlersOperatorTargetsV1.sourceOperator Omega a)

end LogicLineages.PersistentMarking.Paper16ID1ControlledArithmeticTargetsV1
