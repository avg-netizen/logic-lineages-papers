module

public import LogicLineages.NativeModule.PersistentMarking.Paper16RemainingOrdinalTargets
public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalNativeNBGammaTargetsV1

/-! The actual manuscript N_B-critical class at every solution of its
arithmetic equations. This transports the native tower proof without
assuming the desired N_B calibration. The norm function is unchanged. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16OrdinalSemanticsGammaTargetsV1

open Paper16RemainingOrdinalTargets Paper16OrdinalNativeB0TargetsV2
open ActualCollapse NativeTowerSequenceTargets

def SemanticsNBNextGamma : Prop :=
  ∀ A : OrdinalSemantics, NextRange Ordinal.gamma (veblenValue A.fix A.pow)

def SemanticsBaseGamma : Prop :=
  ∀ A : OrdinalSemantics, (baseValue A.fix A.pow A.omega).val = Ordinal.gamma 0

def SemanticsCriticalClass : Prop :=
  ∀ (A : OrdinalSemantics) (g : Ordinal.{0}),
    Critical (veblenValue A.fix A.pow) (baseValue A.fix A.pow A.omega) g ↔
      g ∈ Set.range Ordinal.gamma ∧ g < Ordinal.omega 1

noncomputable def ordinaryCollapse : ActualIndex → Ordinal.{0} :=
  collapse actualNorm (fun g => g ∈ Set.range Ordinal.gamma ∧ g < Ordinal.omega 1)

def SemanticsOrdinaryCollapse : Prop :=
  ∀ (A : OrdinalSemantics) (a : ActualIndex), A.collapse.psi a = ordinaryCollapse a

end LogicLineages.PersistentMarking.Paper16OrdinalSemanticsGammaTargetsV1
