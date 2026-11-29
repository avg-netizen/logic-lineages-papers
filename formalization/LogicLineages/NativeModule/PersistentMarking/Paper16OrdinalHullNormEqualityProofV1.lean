module

public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalHullNormEqualityTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalNormAdditionProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalNormVeblenProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalHullNormGenerationProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalOrdinaryHullComparisonProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalSemanticsGammaProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalHullProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalHullCollapseProofV1
import LogicLineages.NativeModule.PersistentMarking.ActualCollapseNormProof
import LogicLineages.PersistentMarking.ActualOmegaTowerProof

public section
namespace LogicLineages.PersistentMarking.Paper16OrdinalHullNormEqualityProofV1

open Ordinal
open scoped Ordinal
open ActualCollapse Paper16OrdinalHullTargetsV1 Paper16OrdinalHullCollapseTargetsV1
open Paper16OrdinalHullProofV1 Paper16OrdinalHullCollapseProofV1
open Paper16OrdinalNormAdditionProofV1 Paper16OrdinalNormVeblenProofV1
open Paper16OrdinalHullNormGenerationProofV2 Paper16OrdinalOrdinaryHullComparisonProofV1
open Paper16OrdinalSemanticsGammaTargetsV1 Paper16OrdinalSemanticsGammaProofV1
open Paper16OrdinalHullNormEqualityTargetsV1

theorem exact_NormEnvelopeClosed : NormEnvelopeClosed := by
  intro t critical smallT a below previous clause
  have positive : 0 < t := by obtain ⟨i, rfl⟩ := critical; exact gamma_pos
  have normZero : coefficientNorm 0 = 0 := exact_CountableCoefficientNorm 0 zero_lt_omegaOne
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro _
    simpa only [normZero] using positive
  · intro _
    exact exact_NormOmegaThreshold t critical
  · intro x hx y hy smaller
    exact exact_CoefficientNormAddition t critical smallT x y smaller
      (hx ((le_self_add : x ≤ x + y).trans_lt smaller))
      (hy ((le_add_self : y ≤ x + y).trans_lt smaller))
  · intro x hx y hy smaller
    exact exact_CoefficientNormVeblen t critical smallT x y smaller
      (hx ((left_le_veblen x y).trans_lt smaller))
      (hy ((right_le_veblen x y).trans_lt smaller))
  · intro b hb smaller _
    have valueBound := clause b smaller (hb (smaller.trans_le below))
    rw [exact_CountableCoefficientNorm _ (valueBound.trans smallT)]
    exact valueBound

private theorem omegaBelowEndpoint : (ω₁ : Ordinal.{0}) ≤ ActualOmegaTower.endpoint := by
  have two : ActualOmegaTower.argument 2 = ActualOmegaTower.omegaIndex := by
    calc
      ActualOmegaTower.argument 2 = ActualOmegaTower.omegaIndex ^ ActualOmegaTower.argument 1 :=
        ActualCollapse.argument_succ 1
      _ = ActualOmegaTower.omegaIndex := by rw [ActualOmegaTower.exact_LiteralRecurrence.2.2.1, opow_one]
  have below := ActualOmegaTower.exact_BelowEndpoint 2
  rw [two] at below
  exact below.le

theorem exact_HullCollapseOrdinaryUpper : HullCollapseOrdinaryUpper := by
  intro a
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    let t := ordinaryCollapse a
    have laws := exact_OrdinaryCharacterization a
    have critical : t ∈ Set.range gamma := laws.1.1
    have small : t < ω₁ := laws.1.2
    have clause : ∀ b (h : b < a.val), coefficientNorm b < t → recursiveCollapse ω₁ b < t := by
      intro b smaller bound
      let index : ActualIndex := ⟨b, smaller.le.trans a.property⟩
      have earlier : index < a := smaller
      have actualBound := laws.2.1 index earlier bound
      exact (ih index earlier).trans_lt actualBound
    have closed := exact_NormEnvelopeClosed t critical small a.val a.property
      (fun b _ => recursiveCollapse ω₁ b) clause
    have included := exact_HullMinimality ω₁ a.val (fun b _ => recursiveCollapse ω₁ b)
      (normEnvelope t) closed
    apply le_of_not_gt
    intro tooLarge
    have member := (exact_RecursiveCollapseLaws ω₁ a.val).2.2.2 t tooLarge
    have contradiction := included member (small.trans_le omegaBelowEndpoint)
    have normSelf := exact_CountableCoefficientNorm t small
    exact (lt_irrefl t) (by simpa only [normSelf] using contradiction)

theorem exact_OrdinaryHullEquality : OrdinaryHullEquality := by
  intro a
  exact le_antisymm (exact_OrdinaryCollapseHullUpper a) (exact_HullCollapseOrdinaryUpper a)

theorem exact_SemanticsHullCollapse : SemanticsHullCollapse := by
  intro A a
  exact (exact_SemanticsOrdinaryCollapse A a).trans (exact_OrdinaryHullEquality a)

theorem exact_SemanticsHullEndpoint : SemanticsHullEndpoint := by
  intro A
  exact exact_SemanticsHullCollapse A actualEndpoint

#print axioms exact_NormEnvelopeClosed
#print axioms exact_HullCollapseOrdinaryUpper
#print axioms exact_OrdinaryHullEquality
#print axioms exact_SemanticsHullCollapse
#print axioms exact_SemanticsHullEndpoint

end LogicLineages.PersistentMarking.Paper16OrdinalHullNormEqualityProofV1
