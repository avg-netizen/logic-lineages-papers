module

public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalAugmentedEnumTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalNativeNfpTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.NativeTowerTargets

/-! The exact B_0 supplier: an actual orbit from zero enumerates the
zero-augmented range; its actual fixed-point extractor enumerates the next
derivative. No N_B/Gamma identity is assumed. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16OrdinalNativeB0TargetsV2

open OrdinalRealizationTargets OrdinalNativeOrbitProof
open OrdinalOmegaOrbitProof OrdinalArithmeticOrbitProof NativeTowerTargets
open Paper16OrdinalAugmentedEnumTargetsV1

def NextRange (F : Ordinal.{0} → Ordinal.{0}) (h : CountableOrdinal → CountableOrdinal) : Prop :=
  ∀ z : CountableOrdinal,
    IsLeast {g : Ordinal.{0} | z.val < g ∧ g ∈ Set.range F} (h z).val

def NativeAugmentedOrbit : Prop :=
  ∀ (F : Ordinal.{0} → Ordinal.{0}), Order.IsNormal F →
    ∀ h : CountableOrdinal → CountableOrdinal, NextRange F h →
    ∀ a : CountableOrdinal, (orbit .base h NativeTowerTargets.zeroValue a).val = augmentedEnum F a.val

def NativeB0LeastFixed : Prop :=
  ∀ (F : Ordinal.{0} → Ordinal.{0}), Order.IsNormal F →
    (∀ a : Ordinal.{0}, Order.IsSuccLimit (F a)) →
    ∀ h : CountableOrdinal → CountableOrdinal, NextRange F h →
    ∀ z : CountableOrdinal,
      IsLeast {g : Ordinal.{0} | z.val < g ∧ F g = g}
        (towerValue (fixValue successorValue) 0 h z).val

def NativeB0NextDerivative : Prop :=
  ∀ (F : Ordinal.{0} → Ordinal.{0}), Order.IsNormal F →
    (∀ a : Ordinal.{0}, Order.IsSuccLimit (F a)) →
    ∀ h : CountableOrdinal → CountableOrdinal, NextRange F h →
    NextRange (Ordinal.deriv F) (towerValue (fixValue successorValue) 0 h)

end LogicLineages.PersistentMarking.Paper16OrdinalNativeB0TargetsV2
