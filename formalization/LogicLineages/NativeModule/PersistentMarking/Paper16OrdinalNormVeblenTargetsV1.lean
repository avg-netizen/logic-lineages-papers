module

public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalNormPowerTargetsV1

/-! Epsilon gap above Omega and the actual Veblen closure needed by the
reverse coefficient-norm/hull comparison, on the unchanged index domain. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16OrdinalNormVeblenTargetsV1

def EpsilonAboveOmegaEndpoint : Prop :=
  ∀ a : Ordinal.{0}, Ordinal.omega0 ^ a = a → Ordinal.omega 1 < a →
    ActualOmegaTower.endpoint ≤ a

def NormOmegaThreshold : Prop :=
  ∀ t : Ordinal.{0}, t ∈ Set.range Ordinal.gamma →
    ActualCollapse.coefficientNorm (Ordinal.omega 1) < t

def CoefficientNormVeblen : Prop :=
  ∀ t : Ordinal.{0}, t ∈ Set.range Ordinal.gamma → t < Ordinal.omega 1 →
    ∀ x y : Ordinal.{0}, Ordinal.veblen x y < ActualOmegaTower.endpoint →
      ActualCollapse.coefficientNorm x < t → ActualCollapse.coefficientNorm y < t →
      ActualCollapse.coefficientNorm (Ordinal.veblen x y) < t

end LogicLineages.PersistentMarking.Paper16OrdinalNormVeblenTargetsV1
