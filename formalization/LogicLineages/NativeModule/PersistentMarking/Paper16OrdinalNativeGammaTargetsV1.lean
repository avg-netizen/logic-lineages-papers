module

public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalCountableGammaTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalNativeNfpTargetsV1

/-! The actual native fix operator on the ordinary Veblen diagonal.
This is a concrete comparison function; equality with B_1 B_0 Next is
still a separate obligation and is not built into these definitions. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16OrdinalNativeGammaTargetsV1

open OrdinalRealizationTargets OrdinalOmegaOrbitProof OrdinalArithmeticOrbitProof
open Ordinal

def NativeGammaNextExists : Prop :=
  ∃ f : CountableOrdinal → CountableOrdinal,
    (∀ a : CountableOrdinal, (f a).val = veblen a.val 0) ∧
    ∀ z : CountableOrdinal,
      IsLeast {g : Ordinal.{0} | z.val < g ∧ g ∈ Set.range gamma}
        (fixValue successorValue f z).val

def NativeGammaBaseAtOmega : Prop :=
  ∀ f : CountableOrdinal → CountableOrdinal,
    (∀ a : CountableOrdinal, (f a).val = veblen a.val 0) →
    (fixValue successorValue f omegaValue).val = gamma 0

end LogicLineages.PersistentMarking.Paper16OrdinalNativeGammaTargetsV1
