module

public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalSemanticsGammaTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalNativeNBGammaProofV1
import all LogicLineages.PersistentMarking.OrdinalArithmeticOrbitProof
import all LogicLineages.PersistentMarking.OrdinalOmegaOrbitProof

public section
namespace LogicLineages.PersistentMarking.Paper16OrdinalSemanticsGammaProofV1

open OrdinalRealizationTargets OrdinalArithmeticOrbitProof OrdinalOmegaOrbitProof
open NativeTowerSequenceTargets ActualCollapse Paper16RemainingOrdinalTargets
open Paper16OrdinalNativeNBGammaProofV1 Paper16OrdinalSemanticsGammaTargetsV1

private theorem operations (A : OrdinalSemantics) :
    A.omega = omegaValue ∧ A.fix = fixValue successorValue := by
  have hs : A.successor = successorValue := by
    funext z
    exact Subtype.ext (A.arithmetic.2.1 z)
  have hw : A.omega = omegaValue := Subtype.ext A.omegaEquations.1
  refine ⟨hw, ?_⟩
  funext f z
  rw [A.omegaEquations.2.2.2.2 f z, hs, hw]
  rfl

theorem exact_SemanticsNBNextGamma : SemanticsNBNextGamma := by
  intro A
  rw [(operations A).2]
  exact exact_NativeNBNextGamma A.pow (fun a => (A.omegaEquations.2.2.2.1 a).2)

theorem exact_SemanticsBaseGamma : SemanticsBaseGamma := by
  intro A
  rw [(operations A).1, (operations A).2]
  exact exact_NativeNBBaseGamma A.pow (fun a => (A.omegaEquations.2.2.2.1 a).2)

theorem exact_SemanticsCriticalClass : SemanticsCriticalClass := by
  intro A g
  rw [(operations A).1, (operations A).2]
  exact exact_NativeNBCriticalClass A.pow (fun a => (A.omegaEquations.2.2.2.1 a).2) g

theorem exact_SemanticsOrdinaryCollapse : SemanticsOrdinaryCollapse := by
  intro A a
  have same : Critical (veblenValue A.fix A.pow) (baseValue A.fix A.pow A.omega) =
      (fun g => g ∈ Set.range Ordinal.gamma ∧ g < Ordinal.omega 1) := by
    funext g
    exact propext (exact_SemanticsCriticalClass A g)
  change collapse actualNorm
    (Critical (veblenValue A.fix A.pow) (baseValue A.fix A.pow A.omega)) a = ordinaryCollapse a
  rw [same]
  rfl

#print axioms exact_SemanticsNBNextGamma
#print axioms exact_SemanticsBaseGamma
#print axioms exact_SemanticsCriticalClass
#print axioms exact_SemanticsOrdinaryCollapse

end LogicLineages.PersistentMarking.Paper16OrdinalSemanticsGammaProofV1
