module

public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalNativeNfpTargetsV1
import all LogicLineages.PersistentMarking.OrdinalOmegaOrbitProof

public section
namespace LogicLineages.PersistentMarking.Paper16OrdinalNativeNfpProofV1

open Ordinal
open scoped Ordinal
open OrdinalRealizationTargets OrdinalNativeIterationTargets
open OrdinalNativeOrbitProof OrdinalOmegaOrbitProof
open Paper16OrdinalNativeNfpTargetsV1

theorem exact_OmegaOrbitNfp : OmegaOrbitNfp := by
  intro F f hf start
  have equations := orbitEquations .base f start
  have finite : ∀ n : Nat, ∀ count : Countable {b : Ordinal.{0} // b < (n : Ordinal)},
      (orbit .base f start ⟨n, count⟩).val = F^[n] start.val := by
    intro n
    induction n with
    | zero =>
      intro count
      exact congrArg Subtype.val (equations.1 ⟨0, count⟩ rfl)
    | succ n ih =>
      intro count
      let stage : CountableOrdinal := ⟨n + 1, count⟩
      let previous := earlierStage stage ⟨n, Order.lt_add_one_iff.mpr le_rfl⟩
      have step := equations.2.1 previous stage (by rfl)
      change (orbit .base f start stage).val = F^[n + 1] start.val
      rw [step, hf]
      have prior := ih previous.property
      change (orbit .base f start previous).val = F^[n] start.val at prior
      rw [prior, Function.iterate_succ_apply']
  letI : Countable (EarlierStages omegaValue) := omegaValue.property
  let value (b : EarlierStages omegaValue) := (orbit .base f start (earlierStage omegaValue b)).val
  have entirePrefix : (orbit .base f start omegaValue).val = ⨆ b, value b :=
    equations.2.2 omegaValue isSuccLimit_omega0
  rw [entirePrefix, ← iSup_iterate_eq_nfp]
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro b
    obtain ⟨n, hn⟩ := lt_omega0.mp b.property
    have prior := finite n ((hn ▸ (earlierStage omegaValue b).property))
    have same : (earlierStage omegaValue b) = ⟨n, hn ▸ (earlierStage omegaValue b).property⟩ :=
      Subtype.ext hn
    change (orbit .base f start (earlierStage omegaValue b)).val ≤ _
    rw [same, prior]
    exact Ordinal.le_iSup (fun k : Nat => F^[k] start.val) n
  · apply Ordinal.iSup_le
    intro n
    let b : EarlierStages omegaValue := ⟨n, natCast_lt_omega0 n⟩
    have prior : value b = F^[n] start.val := finite n (earlierStage omegaValue b).property
    exact prior.symm.trans_le (Ordinal.le_iSup value b)

theorem exact_NativeFixNfp : NativeFixNfp := by
  intro F s f hs hf z
  unfold fixValue
  rw [exact_OmegaOrbitNfp F f hf, hs]

theorem exact_NativeNormalFixLeast : NativeNormalFixLeast := by
  intro F normal s f hs hf z
  rw [exact_NativeFixNfp F s f hs hf z]
  refine ⟨⟨?_, nfp_fp normal _⟩, ?_⟩
  · exact (Order.lt_add_one_iff.mpr le_rfl).trans_le (le_nfp F _)
  · intro e he
    exact nfp_le_fp normal.monotone (Order.add_one_le_iff.mpr he.1) he.2.le

#print axioms exact_OmegaOrbitNfp
#print axioms exact_NativeFixNfp
#print axioms exact_NativeNormalFixLeast

end LogicLineages.PersistentMarking.Paper16OrdinalNativeNfpProofV1
