module

public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalAssemblyCalibratedTargets
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalAssemblyProof
import LogicLineages.NativeModule.PersistentMarking.Paper16LeastNormBoundProof
import LogicLineages.NativeModule.PersistentMarking.Paper16LeastNormBoundHeightProof
import LogicLineages.NativeModule.PersistentMarking.ActualCalibrationAllProof

public section

namespace LogicLineages.PersistentMarking.Paper16OrdinalAssemblyCalibratedProof
open Ordinal ActualCollapse ConditionalTowerCofinality
open Paper16RemainingOrdinalTargets ExternalOrdinalInterfaceTargets Paper16LeastNormBoundTargets
open Paper16OrdinalAssemblyCalibratedTargets
open ConditionalUpperUniformTargets (UniformAccessibility)

theorem exact_AllTowerCalibration : AllTowerCalibration := ActualCalibrationAll.allTowerCalibration

theorem exact_HeightFromTwoInputs : HeightFromTwoInputs := fun norm uniform =>
  Paper16OrdinalAssemblyProof.exact_HeightFromInputs norm uniform exact_AllTowerCalibration

theorem exact_PrincipalFromTwoInputs : PrincipalFromTwoInputs := fun norm uniform =>
  Paper16OrdinalAssemblyProof.exact_PrincipalFromInputs norm uniform exact_AllTowerCalibration

theorem exact_PrintedFromThreeInputs : PrintedFromThreeInputs := fun citedBH norm uniform identify =>
  Paper16OrdinalAssemblyProof.exact_PrintedFromInputs citedBH norm uniform exact_AllTowerCalibration
    identify

theorem exact_EndpointBelowLeastNormBoundCalibrated : EndpointBelowLeastNormBoundCalibrated :=
  fun β hβ uniform A =>
    Paper16LeastNormBoundHeightProof.exact_EndpointBelowLeastNormBound β hβ uniform
      exact_AllTowerCalibration A

theorem exact_EndpointFromInequality : EndpointFromInequality := by
  intro β hβ uniform ge
  have norm : NormAtActualEndpoint := fun A =>
    (Paper16LeastNormBoundProof.exact_NormTheoremIffAbove β hβ A.endpointValue).2 (ge A)
  exact ⟨fun A => le_antisymm (exact_EndpointBelowLeastNormBoundCalibrated β hβ uniform A) (ge A),
    Paper16OrdinalAssemblyProof.exact_UpperFromInputs norm uniform,
    exact_HeightFromTwoInputs norm uniform, exact_PrincipalFromTwoInputs norm uniform⟩

#print axioms exact_HeightFromTwoInputs
#print axioms exact_PrincipalFromTwoInputs
#print axioms exact_PrintedFromThreeInputs
#print axioms exact_EndpointBelowLeastNormBoundCalibrated
#print axioms exact_EndpointFromInequality

end LogicLineages.PersistentMarking.Paper16OrdinalAssemblyCalibratedProof
