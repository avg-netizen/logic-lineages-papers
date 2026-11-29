module

public import LogicLineages.NativeModule.PersistentMarking.Paper16PohlersOperatorCountableTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16PohlersParameterStagesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16PohlersHullProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalHullCriticalProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalNormalSupportProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalNormalSupportAdditionProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalNormalSupportVeblenProofV1

public section
namespace LogicLineages.PersistentMarking.Paper16PohlersOperatorCountableProofV1

open Ordinal
open Paper16PohlersHullTargetsV1 Paper16PohlersHullProofV1 Paper16PohlersOperatorTargetsV1
open Paper16PohlersOperatorCountableTargetsV1 Paper16PohlersParameterStagesProofV1
open Paper16OrdinalHullTargetsV1 Paper16OrdinalHullCriticalProofV1
open Paper16OrdinalNormalSupportTargetsV1 Paper16OrdinalNormalSupportProofV1
open Paper16OrdinalNormalSupportAdditionProofV1 Paper16OrdinalNormalSupportVeblenProofV1

private theorem componentCritical (X : Set Ordinal.{0}) (g : Ordinal.{0})
    (member : g ∈ parameterComponents X) : g ∈ Set.range gamma := by
  obtain ⟨x, hx⟩ := Set.mem_iUnion.mp member
  obtain ⟨_, hg⟩ := Set.mem_iUnion.mp hx
  exact (exact_NormalSupportElements x g hg).1

theorem exact_ParameterHullSource : ParameterHullSource := by
  classical
  intro Omega critical a X
  let H := parameterHull Omega a X
  have parts := exact_ParameterHullClosure Omega a X
  have closed := parts.1
  have allStages : ∀ n : Nat, ∀ x ∈ parameterStage Omega a X n,
      ∀ g ∈ normalSupport x, g ∈ H := by
    intro n
    induction n with
    | zero =>
      intro x hx g hg
      rcases hx with zeroSeed | omegaSeed | component
      · subst x
        rw [exact_NormalSupportZero] at hg
        exact False.elim (Finset.notMem_empty g hg)
      · subst x
        rw [exact_NormalSupportCriticalRoot Omega critical] at hg
        have equal := Finset.mem_singleton.mp hg
        subst g
        exact closed.2.1
      · rw [exact_NormalSupportCriticalRoot x (componentCritical X x component)] at hg
        have equal := Finset.mem_singleton.mp hg
        subst g
        exact parts.2 component
    | succ n ih =>
      intro x hx g hg
      rcases hx with old | addition | veblen | earlier
      · exact ih x old g hg
      · obtain ⟨y, hy, z, hz, rfl⟩ := addition
        rcases Finset.mem_union.mp (exact_NormalSupportAddition y z hg) with left | right
        · exact ih y hy g left
        · exact ih z hz g right
      · obtain ⟨y, hy, z, hz, rfl⟩ := veblen
        rcases Finset.mem_union.mp (exact_NormalSupportVeblen y z hg) with left | right
        · exact ih y hy g left
        · exact ih z hz g right
      · obtain ⟨y, hy, rfl⟩ := earlier
        by_cases smaller : y < a
        · rw [earlierValue, dif_pos smaller] at hg
          have valueCritical : sourceCollapse Omega y ∈ Set.range gamma := by
            rw [exact_SourceCollapseMatches Omega critical y]
            exact exact_HullCollapseStrongCritical Omega y
          rw [exact_NormalSupportCriticalRoot _ valueCritical] at hg
          have equal := Finset.mem_singleton.mp hg
          subst g
          exact closed.2.2.2.2 y (Set.mem_iUnion.mpr ⟨n, hy⟩) smaller
        · rw [earlierValue, dif_neg smaller, exact_NormalSupportZero] at hg
          exact False.elim (Finset.notMem_empty g hg)
  have cantorian : Cantorian H := by
    intro x
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
      exact allStages n x hn
    · exact exact_NormalSupportGeneration x H closed.1 closed.2.2.1 closed.2.2.2.1
  refine ⟨⟨closed.1, closed.2.1, cantorian, closed.2.2.2.2⟩, ?_⟩
  intro x hx
  apply exact_NormalSupportGeneration x H closed.1 closed.2.2.1 closed.2.2.2.1
  intro g hg
  exact parts.2 (Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨hx, hg⟩⟩)

theorem exact_SourceOperatorCountable : SourceOperatorCountable := by
  intro Omega critical a X countableX
  have source := exact_ParameterHullSource Omega critical a X
  apply (exact_ParameterHullCountable Omega a X countableX).mono
  intro x hx
  exact hx (parameterHull Omega a X) source.1 source.2

#print axioms exact_ParameterHullSource
#print axioms exact_SourceOperatorCountable

end LogicLineages.PersistentMarking.Paper16PohlersOperatorCountableProofV1
