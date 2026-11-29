module

public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalNativeB0TargetsV2

/-! Actual B_0 calibration on the positive ordinary Veblen hierarchy,
including its concrete seed Next=fix pow and all finite iterates. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16OrdinalNativeB0VeblenTargetsV1

open OrdinalRealizationTargets OrdinalArithmeticOrbitProof OrdinalOmegaOrbitProof
open NativeTowerTargets Paper16OrdinalNativeB0TargetsV2

def VeblenPositiveLimits : Prop :=
  ∀ x : Ordinal.{0}, x ≠ 0 → ∀ a : Ordinal.{0}, Order.IsSuccLimit (Ordinal.veblen x a)

def NativeB0VeblenSuccessor : Prop :=
  ∀ x : Ordinal.{0}, x ≠ 0 →
    ∀ h : CountableOrdinal → CountableOrdinal, NextRange (Ordinal.veblen x) h →
    NextRange (Ordinal.veblen (x + 1)) (towerValue (fixValue successorValue) 0 h)

def NativeB0NextCalibration : Prop :=
  ∀ pow : CountableOrdinal → CountableOrdinal,
    (∀ a : CountableOrdinal, (pow a).val = Ordinal.omega0 ^ a.val) →
    NextRange (Ordinal.veblen 2)
      (towerValue (fixValue successorValue) 0 (fixValue successorValue pow))

def NativeB0FiniteCalibration : Prop :=
  ∀ pow : CountableOrdinal → CountableOrdinal,
    (∀ a : CountableOrdinal, (pow a).val = Ordinal.omega0 ^ a.val) →
    ∀ n : Nat, NextRange (Ordinal.veblen ((n : Ordinal.{0}) + 1))
      ((towerValue (fixValue successorValue) 0)^[n] (fixValue successorValue pow))

end LogicLineages.PersistentMarking.Paper16OrdinalNativeB0VeblenTargetsV1
