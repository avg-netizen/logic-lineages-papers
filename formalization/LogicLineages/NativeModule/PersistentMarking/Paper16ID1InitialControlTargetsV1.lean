module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1BoundedTruthTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16PohlersOperatorTargetsV1

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16ID1InitialControlTargetsV1

open Paper16ID1ControlledDerivationTargetsV1

structure InitialHullControl (H : OrdinalOperator) (Omega theta : Ordinal.{0}) : Prop where
  omegaPositive : 0 < Omega
  zeroMember : 0 ∈ H ∅
  omegaMember : Omega ∈ H ∅
  initial : ∀ a : Ordinal.{0}, a < Omega → (a ∈ H ∅ ↔ a < theta)

def SourceInitialControl : Prop := ∀ a : Ordinal.{0},
  InitialHullControl (Paper16PohlersOperatorTargetsV1.sourceOperator (Ordinal.omega 1) a)
    (Ordinal.omega 1) (Paper16PohlersHullTargetsV1.sourceCollapse (Ordinal.omega 1) a)

end LogicLineages.PersistentMarking.Paper16ID1InitialControlTargetsV1
