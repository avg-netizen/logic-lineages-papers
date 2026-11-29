module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1NormAssemblyTargetsV1

/-! The original actual ID1 norm target at the independently source-defined BH.
This proposition has no finite-embedding, leastness or norm assumption. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16ID1ActualNormTargetsV1

def ActualID1Norm : Prop :=
  ExternalOrdinalInterfaceID1Targets.NormTheorem Paper16PohlersHullTargetsV1.bachmannHoward

end LogicLineages.PersistentMarking.Paper16ID1ActualNormTargetsV1
