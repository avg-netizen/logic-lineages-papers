module

public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalSemanticsGammaTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalHullNormGenerationTargetsV2

/-! The original norm-controlled collapse, now with its proved ordinary
critical class. First prove its actual least-clause laws and one inequality
against the component hull. The opposite inequality remains independent. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16OrdinalOrdinaryHullComparisonTargetsV1

open ActualCollapse ConditionalTowerCofinality
open Paper16OrdinalSemanticsGammaTargetsV1 Paper16OrdinalHullCollapseTargetsV1

noncomputable def ordinaryData : CollapseData ActualIndex Ordinal.{0} where
  psi := ordinaryCollapse
  norm := actualNorm
  critical := fun g => g ∈ Set.range Ordinal.gamma ∧ g < Ordinal.omega 1
  one := 1
  endpoint := actualEndpoint
  a := actualArgument

def OrdinaryCharacterization : Prop := CharacterizationP ordinaryData

def OrdinaryCollapseHullUpper : Prop :=
  ∀ a : ActualIndex, ordinaryCollapse a ≤ recursiveCollapse (Ordinal.omega 1) a.val

end LogicLineages.PersistentMarking.Paper16OrdinalOrdinaryHullComparisonTargetsV1
