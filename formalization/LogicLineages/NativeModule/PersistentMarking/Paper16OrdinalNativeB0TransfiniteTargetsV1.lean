module

public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalNativeB0VeblenTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalVeblenNextLimitTargetsV1

/-! Actual full function-space orbit of B_0, at every countable index.
The limit uses the original pointwise supremum convention. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16OrdinalNativeB0TransfiniteTargetsV1

open OrdinalRealizationTargets OrdinalNativeOrbitProof
open OrdinalArithmeticOrbitProof OrdinalOmegaOrbitProof NativeTowerTargets
open Paper16OrdinalNativeB0TargetsV2

def NativeB0TransfiniteCalibration : Prop :=
  ∀ pow : CountableOrdinal → CountableOrdinal,
    (∀ a : CountableOrdinal, (pow a).val = Ordinal.omega0 ^ a.val) →
    ∀ a : CountableOrdinal, NextRange (Ordinal.veblen (1 + a.val))
      (orbit (tier 1) (towerValue (fixValue successorValue) 0) (fixValue successorValue pow) a)

def NativeB0DiagonalCalibration : Prop :=
  ∀ pow : CountableOrdinal → CountableOrdinal,
    (∀ a : CountableOrdinal, (pow a).val = Ordinal.omega0 ^ a.val) →
    ∀ a : CountableOrdinal,
      (orbit (tier 1) (towerValue (fixValue successorValue) 0)
        (fixValue successorValue pow) a NativeTowerTargets.zeroValue).val =
      Ordinal.veblen (1 + a.val) 0

end LogicLineages.PersistentMarking.Paper16OrdinalNativeB0TransfiniteTargetsV1
