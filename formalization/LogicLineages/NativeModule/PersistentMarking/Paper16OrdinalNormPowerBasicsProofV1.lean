module

public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalNormPowerTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalHullNormGenerationProofV2
import LogicLineages.NativeModule.PersistentMarking.ActualCollapseNormProof

public section
namespace LogicLineages.PersistentMarking.Paper16OrdinalNormPowerBasicsProofV1

open Ordinal
open scoped Ordinal
open ActualCollapse Paper16OrdinalHullNormGenerationProofV2 Paper16OrdinalNormPowerTargetsV1

theorem exact_NormMonomialThreshold : NormMonomialThreshold := by
  intro t positive e c cPositive cSmall exponentBound coefficientBound
  change coefficientNorm (ActualOmegaTower.omegaIndex ^ e * c) < t
  have cnf : CNF ActualOmegaTower.omegaIndex (ActualOmegaTower.omegaIndex ^ e * c) = [(e, c)] := by
    simpa only [add_zero, CNF.zero_right] using
      CNF.opow_mul_add (b := ActualOmegaTower.omegaIndex) (e := e) (x := c) (y := 0)
        one_lt_index cPositive.ne' cSmall (opow_pos e (zero_lt_one.trans one_lt_index))
  rw [norm_eq, cnf]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, max_zero]
  apply max_lt coefficientBound
  split
  · exact exponentBound
  · exact positive

theorem exact_NormSubtractOneThreshold : NormSubtractOneThreshold := by
  intro t critical e bound
  obtain ⟨i, rfl⟩ := critical
  rcases le_or_gt ω e with wide | small
  · have same : e - 1 = e := sub_eq_of_add_eq (one_add_of_omega0_le wide)
    simpa only [same] using bound
  · have smaller : e - 1 < ω := (sub_le_self e 1).trans_lt small
    rw [exact_CountableCoefficientNorm _ (smaller.trans omega0_lt_omega_one)]
    exact smaller.trans (omega0_lt_gamma i)

#print axioms exact_NormMonomialThreshold
#print axioms exact_NormSubtractOneThreshold

end LogicLineages.PersistentMarking.Paper16OrdinalNormPowerBasicsProofV1
