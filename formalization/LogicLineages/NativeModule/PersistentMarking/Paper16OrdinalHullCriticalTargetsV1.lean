module

public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalHullOrderTargetsV1
public import Mathlib.SetTheory.Ordinal.Principal

/-! Strong criticality for the explicitly constructed least-missing hull
collapse. This is the ordinary Veblen meaning (`range gamma`), not a claim
about the manuscript's N_B-critical class. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16OrdinalHullCriticalTargetsV1

open Paper16OrdinalHullTargetsV1 Paper16OrdinalHullCollapseTargetsV1

def HullCollapseStrongCritical : Prop :=
  ∀ Omega a : O, recursiveCollapse Omega a ∈ Set.range Ordinal.gamma

end LogicLineages.PersistentMarking.Paper16OrdinalHullCriticalTargetsV1
