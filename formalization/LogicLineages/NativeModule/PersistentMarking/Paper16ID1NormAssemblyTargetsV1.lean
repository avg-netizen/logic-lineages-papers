module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1SemanticCollapseTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1SourceCollapseOrderTargetsV1

/-! This conditional is an assembly obligation, not a proof of the original
norm theorem. The unchanged finite atom embedding remains an explicit input. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16ID1NormAssemblyTargetsV1

def NormFromFiniteEmbedding : Prop :=
  Paper16ID1SemanticCollapseTargetsV1.FiniteAtomEmbedding →
    ExternalOrdinalInterfaceID1Targets.NormTheorem Paper16PohlersHullTargetsV1.bachmannHoward

end LogicLineages.PersistentMarking.Paper16ID1NormAssemblyTargetsV1
