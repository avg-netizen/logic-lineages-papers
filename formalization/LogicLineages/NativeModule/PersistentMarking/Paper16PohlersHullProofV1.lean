module

public import LogicLineages.NativeModule.PersistentMarking.Paper16PohlersHullTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalCanonicalSupportProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalNormalSupportMinimalProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalNormalSupportAdditionProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalNormalSupportVeblenProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalHullProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalHullCollapseProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalHullCriticalProofV1

public section
namespace LogicLineages.PersistentMarking.Paper16PohlersHullProofV1

open Ordinal
open Paper16PohlersHullTargetsV1 Paper16OrdinalHullTargetsV1 Paper16OrdinalHullProofV1
open Paper16OrdinalHullCollapseTargetsV1 Paper16OrdinalHullCollapseProofV1
open Paper16OrdinalHullCriticalProofV1 Paper16OrdinalNormalSupportMinimalProofV1
open Paper16OrdinalNormalSupportAdditionProofV1 Paper16OrdinalNormalSupportVeblenProofV1

theorem exact_SourceHullMatches : SourceHullMatches := by
  intro Omega a previous critical previousCritical
  apply Set.Subset.antisymm
  · intro x hx
    have closed := exact_HullClosure Omega a previous
    exact hx (hull Omega a previous) ⟨closed.1, closed.2.1,
      exact_HullNormalSupport Omega a previous critical previousCritical, closed.2.2.2.2⟩
  · intro x hx H source
    apply exact_HullMinimality Omega a previous H ?_ hx
    refine ⟨source.1, source.2.1, ?_, ?_, source.2.2.2⟩
    · intro y hy z hz
      apply (source.2.2.1 (y + z)).mpr
      intro g hg
      rcases Finset.mem_union.mp (exact_NormalSupportAddition y z hg) with left | right
      · exact (source.2.2.1 y).mp hy g left
      · exact (source.2.2.1 z).mp hz g right
    · intro y hy z hz
      apply (source.2.2.1 (veblen y z)).mpr
      intro g hg
      rcases Finset.mem_union.mp (exact_NormalSupportVeblen y z hg) with left | right
      · exact (source.2.2.1 y).mp hy g left
      · exact (source.2.2.1 z).mp hz g right

theorem exact_SourceCollapseEquation : SourceCollapseEquation := by
  intro Omega a
  exact WellFounded.fix_eq _ _ a

theorem exact_SourceCollapseMatches : SourceCollapseMatches := by
  intro Omega critical a
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    rw [exact_SourceCollapseEquation Omega a, exact_RecursiveCollapseEquation Omega a]
    have previous : (fun b (_ : b < a) => sourceCollapse Omega b) =
        (fun b (_ : b < a) => recursiveCollapse Omega b) := by
      funext b h
      exact ih b h
    rw [previous, exact_SourceHullMatches Omega a (fun b _ => recursiveCollapse Omega b)
      critical (fun b _ => exact_HullCollapseStrongCritical Omega b)]

#print axioms exact_SourceHullMatches
#print axioms exact_SourceCollapseEquation
#print axioms exact_SourceCollapseMatches

end LogicLineages.PersistentMarking.Paper16PohlersHullProofV1
