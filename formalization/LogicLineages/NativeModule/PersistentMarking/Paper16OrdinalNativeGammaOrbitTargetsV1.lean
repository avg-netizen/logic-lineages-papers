module

public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalNativeGammaTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.ActualCollapseDefinitions

/-! Full-prefix orbit of the actual fix/Veblen-diagonal comparison function.
The manuscript N_B still requires a separate equality with this function. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16OrdinalNativeGammaOrbitTargetsV1

open OrdinalRealizationTargets OrdinalNativeOrbitProof
open OrdinalOmegaOrbitProof OrdinalArithmeticOrbitProof

noncomputable def gammaNext (f : CountableOrdinal → CountableOrdinal) := fixValue successorValue f

noncomputable def gammaBase (f : CountableOrdinal → CountableOrdinal) := gammaNext f omegaValue

def NativeGammaOrbit : Prop :=
  ∀ f : CountableOrdinal → CountableOrdinal,
    (∀ a : CountableOrdinal, (f a).val = Ordinal.veblen a.val 0) →
    ∀ a : CountableOrdinal,
      (orbit .base (gammaNext f) (gammaBase f) a).val = Ordinal.gamma a.val

def NativeGammaCriticalClass : Prop :=
  ∀ f : CountableOrdinal → CountableOrdinal,
    (∀ a : CountableOrdinal, (f a).val = Ordinal.veblen a.val 0) →
    ∀ g : Ordinal.{0}, ActualCollapse.Critical (gammaNext f) (gammaBase f) g ↔
      g ∈ Set.range Ordinal.gamma ∧ g < Ordinal.omega 1

def NativeGammaCriticalClassExists : Prop :=
  ∃ f : CountableOrdinal → CountableOrdinal,
    (∀ a : CountableOrdinal, (f a).val = Ordinal.veblen a.val 0) ∧
    ∀ g : Ordinal.{0}, ActualCollapse.Critical (gammaNext f) (gammaBase f) g ↔
      g ∈ Set.range Ordinal.gamma ∧ g < Ordinal.omega 1

end LogicLineages.PersistentMarking.Paper16OrdinalNativeGammaOrbitTargetsV1
