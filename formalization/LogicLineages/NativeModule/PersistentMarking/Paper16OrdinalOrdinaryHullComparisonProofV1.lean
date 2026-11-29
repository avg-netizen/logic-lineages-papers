module

public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalOrdinaryHullComparisonTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalSemanticsGammaProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalHullNormGenerationProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalHullCriticalProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalHullOrderProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalHullCollapseProofV1
import LogicLineages.NativeModule.PersistentMarking.ActualCollapseAssemblyProof
import LogicLineages.PersistentMarking.OrdinalOmegaOrbitProof

public section
namespace LogicLineages.PersistentMarking.Paper16OrdinalOrdinaryHullComparisonProofV1

open ActualCollapse ConditionalTowerCofinality NativeTowerSequenceTargets Paper16RemainingOrdinalTargets
open Paper16OrdinalSemanticsGammaTargetsV1 Paper16OrdinalSemanticsGammaProofV1
open Paper16OrdinalHullCollapseTargetsV1 Paper16OrdinalHullCollapseProofV1
open Paper16OrdinalHullCriticalProofV1 Paper16OrdinalHullOrderProofV1
open Paper16OrdinalHullNormGenerationProofV2 Paper16OrdinalOrdinaryHullComparisonTargetsV1

theorem exact_OrdinaryCharacterization : OrdinaryCharacterization := by
  obtain ⟨Z, s, add, mul, arithmetic⟩ := OrdinalArithmeticOrbitProof.exact_OrdinalArithmeticOrbits
  obtain ⟨w, one, pow, fix, omega, _⟩ :=
    OrdinalOmegaOrbitProof.exact_OrdinalOmegaOrbits Z s add mul arithmetic
  let A : OrdinalSemantics := ⟨Z, s, add, mul, w, one, pow, fix, arithmetic, omega⟩
  have char : CharacterizationP A.collapse :=
    (ActualCollapse.actualTowerHypotheses Z s add mul w one pow fix arithmetic omega).characterization
  have criticalSame : Critical (veblenValue A.fix A.pow) (baseValue A.fix A.pow A.omega) =
      (fun g => g ∈ Set.range Ordinal.gamma ∧ g < Ordinal.omega 1) := by
    funext g
    exact propext (exact_SemanticsCriticalClass A g)
  have dataSame : A.collapse = ordinaryData := by
    change actualData (veblenValue A.fix A.pow) (baseValue A.fix A.pow A.omega) = ordinaryData
    unfold actualData ordinaryData
    rw [criticalSame]
    rfl
  rw [dataSame] at char
  exact char

theorem exact_OrdinaryCollapseHullUpper : OrdinaryCollapseHullUpper := by
  intro a
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    let delta := recursiveCollapse (Ordinal.omega 1) a.val
    have laws := exact_RecursiveCollapseLaws (Ordinal.omega 1) a.val
    apply (exact_OrdinaryCharacterization a).2.2 delta
      ⟨exact_HullCollapseStrongCritical (Ordinal.omega 1) a.val, laws.2.1⟩
    intro b smaller normBound
    have smallerValue : b.val < a.val := smaller
    have below : b.val < ActualOmegaTower.endpoint := smallerValue.trans_le a.property
    have member := exact_NormBoundHullGeneration a.val b.val below normBound
    have strict := exact_HullCollapseMemberStrict (Ordinal.omega 1) b.val a.val smallerValue member
    exact (ih b smaller).trans_lt strict

#print axioms exact_OrdinaryCharacterization
#print axioms exact_OrdinaryCollapseHullUpper

end LogicLineages.PersistentMarking.Paper16OrdinalOrdinaryHullComparisonProofV1
