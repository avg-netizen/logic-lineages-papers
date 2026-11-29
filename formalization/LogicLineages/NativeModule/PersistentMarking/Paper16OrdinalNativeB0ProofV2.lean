module

public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalNativeB0TargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalAugmentedEnumProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalNativeNfpProofV1
import LogicLineages.NativeModule.PersistentMarking.NativeTowerProof
import all LogicLineages.PersistentMarking.OrdinalArithmeticOrbitProof
import all LogicLineages.PersistentMarking.OrdinalOmegaOrbitProof

public section
namespace LogicLineages.PersistentMarking.Paper16OrdinalNativeB0ProofV2

open Ordinal
open OrdinalRealizationTargets OrdinalNativeIterationTargets OrdinalNativeOrbitProof
open OrdinalArithmeticOrbitProof OrdinalOmegaOrbitProof NativeTowerTargets NativeTowerProof
open Paper16OrdinalAugmentedEnumTargetsV1 Paper16OrdinalAugmentedEnumProofV1
open Paper16OrdinalNativeNfpProofV1 Paper16OrdinalNativeB0TargetsV2

private theorem unbounded (F : Ordinal.{0} → Ordinal.{0}) (normal : Order.IsNormal F) :
    ¬ BddAbove (insert 0 (Set.range F)) := by
  intro bounded
  exact normal.strictMono.not_bddAbove_range_of_wellFoundedLT
    (bounded.mono (fun _ hx => Set.mem_insert_of_mem 0 hx))

private theorem nextValue (F : Ordinal.{0} → Ordinal.{0}) (normal : Order.IsNormal F)
    (h : CountableOrdinal → CountableOrdinal) (next : NextRange F h)
    (z : CountableOrdinal) (a : Ordinal.{0}) (hz : z.val = augmentedEnum F a) :
    (h z).val = augmentedEnum F (a + 1) := by
  have normalG := exact_AugmentedNormal F normal
  have greater : z.val < augmentedEnum F (a + 1) := by
    rw [hz]
    exact normalG.strictMono (Order.lt_add_one_iff.mpr le_rfl)
  have positive : (0 : Ordinal.{0}) < augmentedEnum F (a + 1) := zero_le.trans_lt greater
  have member : augmentedEnum F (a + 1) ∈ Set.range F := by
    have inSet := enumOrd_mem (unbounded F normal) (a + 1)
    exact (Set.mem_insert_iff.mp inSet).resolve_left positive.ne'
  apply le_antisymm ((next z).2 ⟨greater, member⟩)
  have above : enumOrd (insert 0 (Set.range F)) a < (h z).val := by
    change augmentedEnum F a < (h z).val
    rw [← hz]
    exact (next z).1.1
  have bound := enumOrd_succ_le (unbounded F normal)
    (Set.mem_insert_of_mem 0 (next z).1.2) above
  simpa only [Order.succ_eq_add_one, augmentedEnum] using bound

theorem exact_NativeAugmentedOrbit : NativeAugmentedOrbit := by
  intro F normal h next a
  have equations := orbitEquations .base h NativeTowerTargets.zeroValue
  have allStages : ∀ p : Ordinal.{0}, ∀ count : Countable {b : Ordinal.{0} // b < p},
      (orbit .base h NativeTowerTargets.zeroValue ⟨p, count⟩).val = augmentedEnum F p := by
    intro p
    induction p using Ordinal.limitRecOn with
    | zero =>
      intro count
      rw [equations.1 ⟨0, count⟩ rfl, exact_AugmentedZero F]
      rfl
    | add_one p ih =>
      intro count
      let stage : CountableOrdinal := ⟨p + 1, count⟩
      let previous := earlierStage stage ⟨p, Order.lt_add_one_iff.mpr le_rfl⟩
      change (orbit .base h NativeTowerTargets.zeroValue stage).val = augmentedEnum F (p + 1)
      rw [equations.2.1 previous stage rfl]
      exact nextValue F normal h next _ p (ih previous.property)
    | limit p limit ih =>
      intro count
      let stage : CountableOrdinal := ⟨p, count⟩
      letI : Countable (EarlierStages stage) := count
      have value := equations.2.2 stage limit
      change (orbit .base h NativeTowerTargets.zeroValue stage).val =
        ⨆ b : EarlierStages stage, (orbit .base h NativeTowerTargets.zeroValue (earlierStage stage b)).val at value
      change (orbit .base h NativeTowerTargets.zeroValue stage).val = augmentedEnum F p
      calc
        _ = ⨆ b : EarlierStages stage,
            (orbit .base h NativeTowerTargets.zeroValue (earlierStage stage b)).val := value
        _ = ⨆ b : EarlierStages stage, augmentedEnum F b.val := by
          exact congrArg (fun g : EarlierStages stage → Ordinal.{0} => ⨆ b, g b)
            (funext fun b => ih b.val b.property (earlierStage stage b).property)
        _ = augmentedEnum F p := ((exact_AugmentedNormal F normal).apply_of_isSuccLimit limit).symm
  exact allStages a.val a.property

theorem exact_NativeB0LeastFixed : NativeB0LeastFixed := by
  intro F normal limits h next z
  let g : CountableOrdinal → CountableOrdinal := fun a =>
    orbit .base h NativeTowerTargets.zeroValue a
  have least := exact_NativeNormalFixLeast (augmentedEnum F) (exact_AugmentedNormal F normal)
    successorValue g (fun _ => rfl) (exact_NativeAugmentedOrbit F normal h next) z
  rw [towerValue_zero]
  change IsLeast {v : Ordinal.{0} | z.val < v ∧ F v = v} (fixValue successorValue g z).val
  have positive : (fixValue successorValue g z).val ≠ 0 := (zero_le.trans_lt least.1.1).ne'
  refine ⟨⟨least.1.1, (exact_AugmentedPositiveFixed F normal limits _ positive).mp least.1.2⟩, ?_⟩
  intro v hv
  exact least.2 ⟨hv.1, (exact_AugmentedPositiveFixed F normal limits v
    (zero_le.trans_lt hv.1).ne').mpr hv.2⟩

theorem exact_NativeB0NextDerivative : NativeB0NextDerivative := by
  intro F normal limits h next z
  simpa only [NextRange, mem_range_deriv normal] using
    exact_NativeB0LeastFixed F normal limits h next z

#print axioms exact_NativeAugmentedOrbit
#print axioms exact_NativeB0LeastFixed
#print axioms exact_NativeB0NextDerivative

end LogicLineages.PersistentMarking.Paper16OrdinalNativeB0ProofV2
