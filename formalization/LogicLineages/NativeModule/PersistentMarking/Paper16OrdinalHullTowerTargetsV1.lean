module

public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalHullCofinalityTargetsV1
public import LogicLineages.PersistentMarking.ActualOmegaTowerTargets

/-! The actual manuscript index sequence in the independently constructed hull
collapse. Identifying this collapse with the manuscript's norm-controlled one
and the cited BH ordinal remains a separate obligation. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16OrdinalHullTowerTargetsV1

open Ordinal ActualOmegaTower Paper16OrdinalHullCollapseTargetsV1

def HullActualTowerCofinality : Prop :=
  recursiveCollapse ω₁ endpoint = ⨆ n : Nat, recursiveCollapse ω₁ (argument n)

end LogicLineages.PersistentMarking.Paper16OrdinalHullTowerTargetsV1
