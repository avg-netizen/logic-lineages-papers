module

public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalNativeB0TransfiniteTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalNativeGammaOrbitTargetsV1

/-! Identify the original B_1 B_0 Next composite at the concrete native
arithmetic semantics. The original definition of ve blenValue is retained.
No collapse/norm/BH identification is built into this comparison. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16OrdinalNativeNBGammaTargetsV1

open OrdinalRealizationTargets OrdinalArithmeticOrbitProof OrdinalOmegaOrbitProof
open Paper16OrdinalNativeB0TargetsV2 Paper16OrdinalNativeGammaOrbitTargetsV1

noncomputable def nativeNB (pow : CountableOrdinal → CountableOrdinal) :=
  NativeTowerSequenceTargets.veblenValue (fixValue successorValue) pow

def ShiftedDiagonalNormal : Prop := Order.IsNormal (fun a : Ordinal.{0} => Ordinal.veblen (1 + a) 0)

def ShiftedDiagonalCritical : Prop := ∀ g : Ordinal.{0},
  Ordinal.veblen (1 + g) 0 = g ↔ g ∈ Set.range Ordinal.gamma

def NativeNBNextGamma : Prop :=
  ∀ pow : CountableOrdinal → CountableOrdinal,
    (∀ a : CountableOrdinal, (pow a).val = Ordinal.omega0 ^ a.val) →
    NextRange Ordinal.gamma (nativeNB pow)

def NativeNBComparison : Prop :=
  ∀ pow : CountableOrdinal → CountableOrdinal,
    (∀ a : CountableOrdinal, (pow a).val = Ordinal.omega0 ^ a.val) →
    ∀ f : CountableOrdinal → CountableOrdinal,
      (∀ a : CountableOrdinal, (f a).val = Ordinal.veblen a.val 0) → nativeNB pow = gammaNext f

def NativeNBBaseGamma : Prop :=
  ∀ pow : CountableOrdinal → CountableOrdinal,
    (∀ a : CountableOrdinal, (pow a).val = Ordinal.omega0 ^ a.val) →
    (NativeTowerSequenceTargets.baseValue (fixValue successorValue) pow omegaValue).val = Ordinal.gamma 0

def NativeNBCriticalClass : Prop :=
  ∀ pow : CountableOrdinal → CountableOrdinal,
    (∀ a : CountableOrdinal, (pow a).val = Ordinal.omega0 ^ a.val) →
    ∀ g : Ordinal.{0}, ActualCollapse.Critical (nativeNB pow)
      (NativeTowerSequenceTargets.baseValue (fixValue successorValue) pow omegaValue) g ↔
      g ∈ Set.range Ordinal.gamma ∧ g < Ordinal.omega 1

end LogicLineages.PersistentMarking.Paper16OrdinalNativeNBGammaTargetsV1
