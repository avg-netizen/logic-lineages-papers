module

public import LogicLineages.NativeModule.PersistentMarking.Paper16PohlersOperatorCountableTargetsV1

public section
namespace LogicLineages.PersistentMarking.Paper16PohlersParameterStagesProofV1

open Paper16PohlersHullTargetsV1 Paper16OrdinalHullTargetsV1
open Paper16OrdinalNormalSupportTargetsV1 Paper16PohlersOperatorCountableTargetsV1

private theorem stageMonotone (Omega a : Ordinal.{0}) (X : Set Ordinal.{0}) :
    Monotone (parameterStage Omega a X) := by
  apply monotone_nat_of_le_succ
  intro n x hx
  exact Or.inl hx

theorem exact_ParameterHullClosure : ParameterHullClosure := by
  intro Omega a X
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact Set.mem_iUnion.mpr ⟨0, Or.inl rfl⟩
  · exact Set.mem_iUnion.mpr ⟨0, Or.inr (Or.inl rfl)⟩
  · intro x hx y hy
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
    exact Set.mem_iUnion.mpr ⟨max m n + 1, Or.inr (Or.inl
      ⟨x, stageMonotone Omega a X (Nat.le_max_left m n) hm,
       y, stageMonotone Omega a X (Nat.le_max_right m n) hn, rfl⟩)⟩
  · intro x hx y hy
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
    exact Set.mem_iUnion.mpr ⟨max m n + 1, Or.inr (Or.inr (Or.inl
      ⟨x, stageMonotone Omega a X (Nat.le_max_left m n) hm,
       y, stageMonotone Omega a X (Nat.le_max_right m n) hn, rfl⟩))⟩
  · intro b hb smaller
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hb
    refine Set.mem_iUnion.mpr ⟨n + 1, Or.inr (Or.inr (Or.inr ⟨b, hn, ?_⟩))⟩
    simp only [earlierValue, dif_pos smaller]
  · intro x hx
    exact Set.mem_iUnion.mpr ⟨0, Or.inr (Or.inr hx)⟩

theorem exact_ParameterHullCountable : ParameterHullCountable := by
  intro Omega a X countableX
  have components : (parameterComponents X).Countable := countableX.biUnion
    (fun x _ => (normalSupport x).finite_toSet.countable)
  apply Set.countable_iUnion
  intro n
  induction n with
  | zero => exact (components.insert Omega).insert 0
  | succ n ih =>
    exact ih.union ((ih.image2 ih (· + ·)).union
      ((ih.image2 ih Ordinal.veblen).union
        (ih.image (earlierValue a (fun b _ => sourceCollapse Omega b)))))

#print axioms exact_ParameterHullClosure
#print axioms exact_ParameterHullCountable

end LogicLineages.PersistentMarking.Paper16PohlersParameterStagesProofV1
