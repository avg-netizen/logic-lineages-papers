module

public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalHullCollapseTargetsV1

/-! Order laws for the concrete finite-stage hull collapse only. The manuscript
uses a separately defined norm-controlled critical collapse, whose comparison
with this construction remains an obligation. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16OrdinalHullOrderTargetsV1

open Paper16OrdinalHullTargetsV1 Paper16OrdinalHullCollapseTargetsV1

noncomputable def recursiveHull (Omega a : O) : Set O :=
  hull Omega a (fun b _ => recursiveCollapse Omega b)

def HullIndexMonotonicity : Prop :=
  ∀ Omega : O, Monotone (recursiveHull Omega)

def HullCollapseMonotonicity : Prop :=
  ∀ Omega : O, Monotone (recursiveCollapse Omega)

def HullCollapseMemberStrict : Prop :=
  ∀ Omega a b : O, a < b → a ∈ recursiveHull Omega b →
    recursiveCollapse Omega a < recursiveCollapse Omega b

end LogicLineages.PersistentMarking.Paper16OrdinalHullOrderTargetsV1
