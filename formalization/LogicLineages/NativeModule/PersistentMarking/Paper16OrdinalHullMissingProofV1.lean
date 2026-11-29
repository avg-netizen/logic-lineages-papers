module

public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalHullMissingTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalHullProofV1

public section

namespace LogicLineages.PersistentMarking.Paper16OrdinalHullMissingProofV1

open Ordinal
open Paper16OrdinalHullTargetsV1 Paper16OrdinalHullProofV1
open Paper16OrdinalHullMissingTargetsV1

theorem exact_CountableOmission : CountableOmission := by
  intro H countableH
  let D : Set O := H ∩ Set.Iio ω₁
  have countableD : D.Countable := countableH.mono Set.inter_subset_left
  letI : Countable D := countableD.to_subtype
  let f : D → O := fun x => x.val + 1
  have small : ∀ x : D, f x < ω₁ := fun x =>
    (Cardinal.isSuccLimit_omega 1).add_one_lt x.property.2
  let θ : O := ⨆ x : D, f x
  have thetaSmall : θ < ω₁ := Ordinal.iSup_lt_omega_one small
  refine ⟨θ, thetaSmall, ?_⟩
  intro member
  let x : D := ⟨θ, member, thetaSmall⟩
  have step : θ + 1 ≤ θ := Ordinal.le_iSup f x
  exact (not_lt_of_ge step) (Order.lt_add_one_iff.mpr le_rfl)

theorem exact_LeastMissingLaws : LeastMissingLaws := by
  intro H countableH
  obtain ⟨θ, small, missing⟩ := exact_CountableOmission H countableH
  have nonemptyMissing : ({x : O | x ∉ H} : Set O).Nonempty := ⟨θ, missing⟩
  have missingLeast : leastMissing H ∉ H := csInf_mem nonemptyMissing
  have least : ∀ x : O, x ∉ H → leastMissing H ≤ x := by
    intro x hx
    exact csInf_le (OrderBot.bddBelow _) hx
  refine ⟨(least θ missing).trans_lt small, missingLeast, ?_⟩
  intro x smaller
  by_contra missingX
  exact (not_le_of_gt smaller) (least x missingX)

theorem exact_HullMissingLaws : HullMissingLaws := by
  intro Omega a previous
  exact exact_LeastMissingLaws _ (exact_HullCountability Omega a previous)

#print axioms exact_CountableOmission
#print axioms exact_LeastMissingLaws
#print axioms exact_HullMissingLaws

end LogicLineages.PersistentMarking.Paper16OrdinalHullMissingProofV1
