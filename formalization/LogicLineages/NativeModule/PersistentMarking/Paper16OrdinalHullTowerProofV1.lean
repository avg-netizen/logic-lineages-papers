module

public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalHullTowerTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalHullCofinalityProofV1
import LogicLineages.PersistentMarking.ActualOmegaTowerProof

public section

namespace LogicLineages.PersistentMarking.Paper16OrdinalHullTowerProofV1

open ActualOmegaTower Paper16OrdinalHullCofinalityProofV1
open Paper16OrdinalHullTowerTargetsV1

theorem exact_HullActualTowerCofinality : HullActualTowerCofinality := by
  exact exact_HullCollapseCofinality endpoint argument exact_StrictlyIncreasing.monotone
    (fun n => (exact_BelowEndpoint n).le) (fun x hx => (exact_Cofinal x).mp hx)

#print axioms exact_HullActualTowerCofinality

end LogicLineages.PersistentMarking.Paper16OrdinalHullTowerProofV1
