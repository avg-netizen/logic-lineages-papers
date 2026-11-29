module

public import LogicLineages.NativeModule.PersistentMarking.Paper16PohlersBHTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16PohlersHullProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalHullNormEqualityProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalNormVeblenProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalCountableGammaProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalOmegaCriticalProofV1
import LogicLineages.NativeModule.PersistentMarking.ActualCollapseAssemblyProof
import LogicLineages.NativeModule.PersistentMarking.ActualCollapseNormProof
import LogicLineages.PersistentMarking.ActualOmegaTowerProof

public section
namespace LogicLineages.PersistentMarking.Paper16PohlersBHProofV2

open Ordinal
open scoped Ordinal
open ActualCollapse ActualOmegaTower Paper16RemainingOrdinalTargets
open Paper16PohlersHullTargetsV1 Paper16PohlersHullProofV1 Paper16PohlersBHTargetsV2
open Paper16OrdinalHullNormEqualityProofV1 Paper16OrdinalNormVeblenProofV1
open Paper16OrdinalCountableGammaProofV1 Paper16OrdinalOmegaCriticalProofV1

theorem exact_EpsilonOmegaEquation : EpsilonOmegaEquation := by
  have small : ∀ a : Ordinal.{0}, a < ω₁ → epsilon a < ω₁ := by
    intro a ha
    have index : (1 : Ordinal.{0}) < gamma a := one_lt_omega0.trans (omega0_lt_gamma a)
    have lower : a ≤ veblen (gamma a) 0 := by
      simpa only [veblen_gamma_zero] using (show a ≤ gamma a from strictMono_gamma.le_apply)
    have bound : veblen 1 a ≤ veblen (gamma a) 0 := veblen_le_veblen_iff.mpr
      (Or.inr (Or.inl ⟨index, lower⟩))
    have smaller : veblen 1 a ≤ gamma a := by simpa only [veblen_gamma_zero] using bound
    exact smaller.trans_lt (exact_CountableGamma a ha)
  apply le_antisymm
  · exact ((isNormal_veblen 1).le_iff_forall_le (Cardinal.isSuccLimit_omega 1)).mpr
      (fun a ha => (small a ha).le)
  · exact (isNormal_veblen 1).strictMono.le_apply

theorem exact_EndpointEpsilonEquation : EndpointEpsilonEquation := by
  have two : argument 2 = omegaIndex := by
    calc
      argument 2 = omegaIndex ^ argument 1 := ActualCollapse.argument_succ 1
      _ = omegaIndex := by rw [exact_LiteralRecurrence.2.2.1, opow_one]
  have above : (ω₁ : Ordinal.{0}) < endpoint := by
    have below := exact_BelowEndpoint 2
    rw [two] at below
    exact below
  have fixed : ω ^ endpoint = endpoint := by
    apply le_antisymm
    · calc
        ω ^ endpoint ≤ (ω₁ : Ordinal.{0}) ^ endpoint :=
          opow_le_opow_left endpoint omega0_lt_omega_one.le
        _ = endpoint := exact_EndpointFixedPoint
    · exact right_le_opow endpoint one_lt_omega0
  have epsilonAbove : (ω₁ : Ordinal.{0}) < epsilon (ω₁ + 1) := by
    calc
      (ω₁ : Ordinal.{0}) = epsilon ω₁ := exact_EpsilonOmegaEquation.symm
      _ < epsilon (ω₁ + 1) := (isNormal_veblen 1).strictMono (Order.lt_add_one_iff.mpr le_rfl)
  apply le_antisymm
  · exact exact_EpsilonAboveOmegaEndpoint _ (omega0_opow_epsilon _) epsilonAbove
  · have equation : epsilon (ω₁ + 1) = nfp (fun a : Ordinal.{0} => ω ^ a) (ω₁ + 1) := by
      have omegaEquation : epsilon (ω₁ : Ordinal.{0}) = (ω₁ : Ordinal.{0}) := exact_EpsilonOmegaEquation
      have result := epsilon_succ_eq_nfp (ω₁ : Ordinal.{0})
      simpa only [Order.succ_eq_add_one, omegaEquation] using result
    rw [equation]
    exact nfp_le_fp (isNormal_opow one_lt_omega0).monotone (Order.add_one_le_iff.mpr above) fixed.le

theorem exact_ActualEndpointBH : ActualEndpointBH := by
  intro A
  rw [bachmannHoward, exact_SourceCollapseMatches (ω₁ : Ordinal.{0}) exact_OmegaOneStrongCritical,
    ← exact_EndpointEpsilonEquation]
  exact exact_SemanticsHullEndpoint A

theorem exact_CitedEndpointIdentification : CitedEndpointIdentification := by
  intro A
  change A.endpointValue = bachmannHoward
  exact exact_ActualEndpointBH A

theorem exact_TowerCofinalityAtBH : TowerCofinalityAtBH := by
  intro A
  refine ⟨?_, exact_ActualEndpointBH A⟩
  exact ActualCollapse.actualTowerSupremum A.zero A.successor A.add A.mul A.omega A.one A.pow A.fix
    A.arithmetic A.omegaEquations

#print axioms exact_EpsilonOmegaEquation
#print axioms exact_EndpointEpsilonEquation
#print axioms exact_ActualEndpointBH
#print axioms exact_CitedEndpointIdentification
#print axioms exact_TowerCofinalityAtBH

end LogicLineages.PersistentMarking.Paper16PohlersBHProofV2
