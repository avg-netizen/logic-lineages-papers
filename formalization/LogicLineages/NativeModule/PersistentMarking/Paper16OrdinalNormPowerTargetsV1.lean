module

public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalNormAdditionTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalHullNormGenerationTargetsV2

/-! Actual coefficient-norm bounds for principal monomials, the base-Omega
quotient/remainder and omega exponentiation. These retain the original norm. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16OrdinalNormPowerTargetsV1

open ActualCollapse

def NormMonomialThreshold : Prop :=
  ∀ t : Ordinal.{0}, 0 < t →
    ∀ e c : Ordinal.{0}, 0 < c → c < Ordinal.omega 1 →
      coefficientNorm e < t → c < t → coefficientNorm ((Ordinal.omega 1) ^ e * c) < t

def NormSubtractOneThreshold : Prop :=
  ∀ t : Ordinal.{0}, t ∈ Set.range Ordinal.gamma →
    ∀ e : Ordinal.{0}, coefficientNorm e < t → coefficientNorm (e - 1) < t

def NormDivModThreshold : Prop :=
  ∀ t : Ordinal.{0}, t ∈ Set.range Ordinal.gamma → t < Ordinal.omega 1 →
    ∀ a : Ordinal.{0}, a < ActualOmegaTower.endpoint → coefficientNorm a < t →
      coefficientNorm (a / (Ordinal.omega 1)) < t ∧ a % (Ordinal.omega 1) < t

def NormOmegaPowerThreshold : Prop :=
  ∀ t : Ordinal.{0}, t ∈ Set.range Ordinal.gamma → t < Ordinal.omega 1 →
    ∀ a : Ordinal.{0}, a < ActualOmegaTower.endpoint → coefficientNorm a < t →
      coefficientNorm (Ordinal.omega0 ^ a) < t

end LogicLineages.PersistentMarking.Paper16OrdinalNormPowerTargetsV1
