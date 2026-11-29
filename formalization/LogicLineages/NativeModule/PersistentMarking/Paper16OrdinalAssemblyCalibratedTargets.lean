module

public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalAssemblyTargets
public import LogicLineages.NativeModule.PersistentMarking.Paper16LeastNormBoundTargets

@[expose] public section

/-! # Paper 16 ordinal assembly after the calibration

Frozen before proof (local Fable-trio round, 28 November 2026, root lane). `AllTowerCalibration`
is now a theorem (`ActualCalibrationAll.allTowerCalibration`), so it leaves the list of inputs.
What the four printed ordinal statements still need, named and not asserted here:

- `UniformAccessibility` (`lem:arithmetic-accessibility`);
- the cited norm theorem — equivalently, for the least norm bound `β` of the formal calculus,
  the single inequality `β ≤ ψ_B(ε_{Ω+1})`;
- for the printed ordinal name only: `IdentifyCitedEndpoint citedBH`. -/

namespace LogicLineages.PersistentMarking.Paper16OrdinalAssemblyCalibratedTargets
open Ordinal ActualCollapse ConditionalTowerCofinality
open Paper16RemainingOrdinalTargets ExternalOrdinalInterfaceTargets Paper16LeastNormBoundTargets
open ConditionalUpperUniformTargets (UniformAccessibility)
open ConditionalHeightEffectiveTargets (HeightIsBHEffective)
open ConditionalMain16UniformEffectiveCodedTargets (Main16StatementCodedEffective)

/-- `thm:height` and `thm:main` at the actual endpoint from the norm theorem there and
accessibility. -/
def HeightFromTwoInputs : Prop :=
  NormAtActualEndpoint → UniformAccessibility → HeightAtActualEndpoint

def PrincipalFromTwoInputs : Prop :=
  NormAtActualEndpoint → UniformAccessibility → PrincipalAtActualEndpoint

/-- The four printed statements at an independently specified ordinal, from three inputs. -/
def PrintedFromThreeInputs : Prop :=
  ∀ citedBH : Ordinal.{0},
    ExternalOrdinalInterfaceID1Targets.NormTheorem citedBH → UniformAccessibility →
    IdentifyCitedEndpoint citedBH →
    ConditionalUpperTargets.UpperStatement citedBH ∧
    (∀ A : OrdinalSemantics, (⨆ n, A.collapse.psi (actualArgument n)) = citedBH) ∧
    HeightIsBHEffective citedBH ∧ Main16StatementCodedEffective citedBH

/-- With accessibility alone, the collapse endpoint is at most the least norm bound. -/
def EndpointBelowLeastNormBoundCalibrated : Prop :=
  ∀ β : Ordinal.{0}, LeastNormBound β → UniformAccessibility →
    ∀ A : OrdinalSemantics, A.endpointValue ≤ β

/-- The statements at the actual endpoint from accessibility and the one cited inequality:
the least norm bound is at most the collapse endpoint. Then the two are equal. -/
def EndpointFromInequality : Prop :=
  ∀ β : Ordinal.{0}, LeastNormBound β → UniformAccessibility →
    (∀ A : OrdinalSemantics, β ≤ A.endpointValue) →
    (∀ A : OrdinalSemantics, A.endpointValue = β) ∧
    UpperAtActualEndpoint ∧ HeightAtActualEndpoint ∧ PrincipalAtActualEndpoint

end LogicLineages.PersistentMarking.Paper16OrdinalAssemblyCalibratedTargets
