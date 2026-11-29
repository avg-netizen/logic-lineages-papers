module

public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalHullCriticalTargetsV1

/-! The countable part of the concrete hull is exactly the initial segment
below its least missing ordinal, with Omega interpreted as omega-one. This
does not identify its collapse with the manuscript's N_B-critical collapse. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16OrdinalHullInitialTargetsV1

open Ordinal
open Paper16OrdinalHullTargetsV1 Paper16OrdinalHullCollapseTargetsV1
open Paper16OrdinalHullOrderTargetsV1

def HullCountableInitialSegment : Prop :=
  ∀ a : O, recursiveHull ω₁ a ∩ Set.Iio ω₁ = Set.Iio (recursiveCollapse ω₁ a)

end LogicLineages.PersistentMarking.Paper16OrdinalHullInitialTargetsV1
