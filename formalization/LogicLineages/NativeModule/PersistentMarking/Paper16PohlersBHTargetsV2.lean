module

public import LogicLineages.NativeModule.PersistentMarking.Paper16PohlersHullTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalHullNormEqualityTargetsV1

/-! The BH ordinal here is the independent source-collapse value at
epsilon(Omega+1), following Pohlers9.5.6. The actual native/norm-controlled
endpoint and its tower are compared to that source value, not renamed. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16PohlersBHTargetsV2

open Paper16RemainingOrdinalTargets Paper16PohlersHullTargetsV1

def EpsilonOmegaEquation : Prop := (Ordinal.epsilon (Ordinal.omega 1) : Ordinal.{0}) = Ordinal.omega 1

def EndpointEpsilonEquation : Prop :=
  ActualOmegaTower.endpoint = Ordinal.epsilon (Ordinal.omega 1 + 1)

def ActualEndpointBH : Prop := ∀ A : OrdinalSemantics, A.endpointValue = bachmannHoward

def CitedEndpointIdentification : Prop := IdentifyCitedEndpoint bachmannHoward

def TowerCofinalityAtBH : Prop := CofinalityAtCitedOrdinal bachmannHoward

end LogicLineages.PersistentMarking.Paper16PohlersBHTargetsV2
