module

public import LogicLineages.NativeModule.PersistentMarking.Paper16PohlersBHTargetsV2

/-! Frozen exact statement for Paper16 ordinals.tex, lemma tower-cofinality.
BH is the independent sourceCollapse omega-one at epsilon(omega-one+1),
defined through the least Cantorian seeded hull, with no norm theorem premise. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16TowerCofinalitySourceTargetsV2

open Paper16RemainingOrdinalTargets Paper16PohlersHullTargetsV1 ActualCollapse

def FullTowerCofinality : Prop :=
  ∀ A : OrdinalSemantics,
    (⨆ n : Nat, A.collapse.psi (actualArgument n)) = A.endpointValue ∧
      A.endpointValue = bachmannHoward

end LogicLineages.PersistentMarking.Paper16TowerCofinalitySourceTargetsV2
