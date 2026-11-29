module

public import LogicLineages.NativeModule.PersistentMarking.Paper16PohlersOperatorTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16PohlersHullProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalOmegaCriticalProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalHullCriticalProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalHullInitialProofV1

public section
namespace LogicLineages.PersistentMarking.Paper16PohlersOperatorProofV1

open Ordinal
open scoped Ordinal
open Paper16PohlersHullTargetsV1 Paper16PohlersHullProofV1 Paper16PohlersOperatorTargetsV1
open Paper16OrdinalOmegaCriticalProofV1 Paper16OrdinalHullCriticalProofV1
open Paper16OrdinalHullCollapseTargetsV1 Paper16OrdinalHullInitialProofV1

theorem exact_SeededSourceClosure : SeededSourceClosure := by
  intro Omega a previous X
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro H closed _
    exact closed.1
  · intro H closed _
    exact closed.2.1
  · intro x
    constructor
    · intro hx g hg H closed contains
      exact (closed.2.2.1 x).mp (hx H closed contains) g hg
    · intro components H closed contains
      apply (closed.2.2.1 x).mpr
      intro g hg
      exact components g hg H closed contains
  · intro b hb smaller H closed contains
    exact closed.2.2.2 b (hb H closed contains) smaller
  · intro x hx H _ contains
    exact contains hx

theorem exact_SourceOperatorAbsorption : SourceOperatorAbsorption := by
  intro Omega a X Y contains x hx
  exact hx (sourceOperator Omega a X)
    (exact_SeededSourceClosure Omega a (fun b _ => sourceCollapse Omega b) X).1 contains

theorem exact_SourceOperatorMonotone : SourceOperatorMonotone := by
  intro Omega a X Y subset x hx H closed contains
  exact hx H closed (subset.trans contains)

theorem exact_SourceOperatorEmpty : SourceOperatorEmpty := by
  intro Omega a
  apply Set.Subset.antisymm
  · intro x hx H closed
    exact hx H closed (Set.empty_subset H)
  · intro x hx H closed _
    exact hx H closed

theorem exact_SourceOperatorIndexMonotone : SourceOperatorIndexMonotone := by
  intro Omega X a b smaller x hx H closed contains
  apply hx H ?_ contains
  refine ⟨closed.1, closed.2.1, closed.2.2.1, ?_⟩
  intro c hc before
  exact closed.2.2.2 c hc (before.trans_le smaller)

theorem exact_SourceOperatorTransitive : SourceOperatorTransitive := by
  intro a
  rw [exact_SourceOperatorEmpty]
  have previous : (fun b (_ : b < a) => sourceCollapse ω₁ b) =
      (fun b (_ : b < a) => recursiveCollapse ω₁ b) := by
    funext b _
    exact exact_SourceCollapseMatches ω₁ exact_OmegaOneStrongCritical b
  rw [previous, exact_SourceHullMatches ω₁ a (fun b _ => recursiveCollapse ω₁ b)
    exact_OmegaOneStrongCritical (fun b _ => exact_HullCollapseStrongCritical ω₁ b),
    exact_SourceCollapseMatches ω₁ exact_OmegaOneStrongCritical a]
  exact exact_HullCountableInitialSegment a

#print axioms exact_SeededSourceClosure
#print axioms exact_SourceOperatorAbsorption
#print axioms exact_SourceOperatorMonotone
#print axioms exact_SourceOperatorEmpty
#print axioms exact_SourceOperatorIndexMonotone
#print axioms exact_SourceOperatorTransitive

end LogicLineages.PersistentMarking.Paper16PohlersOperatorProofV1
