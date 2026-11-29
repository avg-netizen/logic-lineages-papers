module

public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalNativeNBGammaTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalNativeB0TransfiniteProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalNativeB0VeblenProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalNativeNfpProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalNativeGammaProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalNativeGammaOrbitProofV1
import LogicLineages.NativeModule.PersistentMarking.NativeTowerProof
import all LogicLineages.PersistentMarking.OrdinalArithmeticOrbitProof
import all LogicLineages.PersistentMarking.OrdinalOmegaOrbitProof

public section
namespace LogicLineages.PersistentMarking.Paper16OrdinalNativeNBGammaProofV1

open Ordinal
open scoped Ordinal
open OrdinalRealizationTargets OrdinalNativeOrbitProof OrdinalArithmeticOrbitProof OrdinalOmegaOrbitProof
open NativeTowerTargets NativeTowerProof NativeTowerSequenceTargets
open Paper16OrdinalNativeB0TargetsV2 Paper16OrdinalNativeB0TransfiniteProofV1
open Paper16OrdinalNativeB0VeblenProofV1 Paper16OrdinalNativeNfpProofV1
open Paper16OrdinalNativeGammaProofV1 Paper16OrdinalNativeGammaOrbitTargetsV1
open Paper16OrdinalNativeGammaOrbitProofV1 Paper16OrdinalNativeNBGammaTargetsV1

theorem exact_ShiftedDiagonalNormal : ShiftedDiagonalNormal :=
  isNormal_veblen_zero.comp (isNormal_add_right 1)

theorem exact_ShiftedDiagonalCritical : ShiftedDiagonalCritical := by
  intro g
  constructor
  · intro fixed
    have nonzero : (1 : Ordinal.{0}) + g ≠ 0 := (zero_lt_one.trans_le le_self_add).ne'
    have limit : Order.IsSuccLimit g := fixed ▸ exact_VeblenPositiveLimits (1 + g) nonzero 0
    have absorb := one_add_of_omega0_le (omega0_le_of_isSuccLimit limit)
    apply mem_range_gamma.mpr
    simpa only [absorb] using fixed
  · intro critical
    obtain ⟨i, hi⟩ := critical
    have wide : ω ≤ g := (omega0_lt_gamma i).le.trans_eq hi
    have absorb := one_add_of_omega0_le wide
    simpa only [absorb] using mem_range_gamma.mp (show g ∈ Set.range gamma from ⟨i, hi⟩)

theorem exact_NativeNBNextGamma : NativeNBNextGamma := by
  intro pow hpow z
  let diagonal : CountableOrdinal → CountableOrdinal := fun a =>
    orbit (tier 1) (towerValue (fixValue successorValue) 0)
      (fixValue successorValue pow) a NativeTowerTargets.zeroValue
  have least := exact_NativeNormalFixLeast (fun a => veblen (1 + a) 0)
    exact_ShiftedDiagonalNormal successorValue diagonal (fun _ => rfl)
    (exact_NativeB0DiagonalCalibration pow hpow) z
  change IsLeast {g : Ordinal.{0} | z.val < g ∧ g ∈ Set.range gamma} (nativeNB pow z).val
  rw [nativeNB, veblenValue, towerValue_one]
  change IsLeast {g : Ordinal.{0} | z.val < g ∧ g ∈ Set.range gamma}
    (fixValue successorValue diagonal z).val
  refine ⟨⟨least.1.1, (exact_ShiftedDiagonalCritical _).mp least.1.2⟩, ?_⟩
  intro g hg
  exact least.2 ⟨hg.1, (exact_ShiftedDiagonalCritical g).mpr hg.2⟩

theorem exact_NativeNBComparison : NativeNBComparison := by
  intro pow hpow f hf
  funext z
  have other : IsLeast {g : Ordinal.{0} | z.val < g ∧ g ∈ Set.range gamma}
      (gammaNext f z).val := by
    simpa only [gammaNext, mem_range_gamma] using
      exact_NativeNormalFixLeast (fun a => veblen a 0) isNormal_veblen_zero
        successorValue f (fun _ => rfl) hf z
  exact Subtype.ext ((exact_NativeNBNextGamma pow hpow z).unique other)

theorem exact_NativeNBBaseGamma : NativeNBBaseGamma := by
  intro pow hpow
  obtain ⟨f, hf, _⟩ := exact_NativeGammaNextExists
  change (nativeNB pow omegaValue).val = gamma 0
  rw [exact_NativeNBComparison pow hpow f hf]
  exact exact_NativeGammaBaseAtOmega f hf

theorem exact_NativeNBCriticalClass : NativeNBCriticalClass := by
  intro pow hpow g
  obtain ⟨f, hf, _⟩ := exact_NativeGammaNextExists
  change ActualCollapse.Critical (nativeNB pow) (nativeNB pow omegaValue) g ↔ _
  rw [exact_NativeNBComparison pow hpow f hf]
  exact exact_NativeGammaCriticalClass f hf g

#print axioms exact_ShiftedDiagonalNormal
#print axioms exact_ShiftedDiagonalCritical
#print axioms exact_NativeNBNextGamma
#print axioms exact_NativeNBComparison
#print axioms exact_NativeNBBaseGamma
#print axioms exact_NativeNBCriticalClass

end LogicLineages.PersistentMarking.Paper16OrdinalNativeNBGammaProofV1
