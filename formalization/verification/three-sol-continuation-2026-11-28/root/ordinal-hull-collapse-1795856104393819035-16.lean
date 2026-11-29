module

public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalHullCollapseTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalHullMissingProofV1

public section

namespace LogicLineages.PersistentMarking.Paper16OrdinalHullCollapseProofV1

open Paper16OrdinalHullTargetsV1 Paper16OrdinalHullProofV1
open Paper16OrdinalHullMissingTargetsV1 Paper16OrdinalHullMissingProofV1
open Paper16OrdinalHullCollapseTargetsV1

theorem exact_RecursiveCollapseEquation : RecursiveCollapseEquation := by
  intro Omega a
  exact WellFounded.fix_eq _ _ a

theorem exact_RecursiveCollapseLaws : RecursiveCollapseLaws := by
  intro Omega a
  let previous : ∀ b : O, b < a → O := fun b _ => recursiveCollapse Omega b
  have laws := exact_HullMissingLaws Omega a previous
  have missing : recursiveCollapse Omega a ∉ hull Omega a previous := by
    rw [exact_RecursiveCollapseEquation Omega a]
    exact laws.2.1
  have positive : 0 < recursiveCollapse Omega a := by
    by_contra notPositive
    have zero : recursiveCollapse Omega a = 0 :=
      le_antisymm (not_lt.mp notPositive) (zero_le _)
    apply missing
    rw [zero]
    exact (exact_HullClosure Omega a previous).1
  refine ⟨positive, ?_, missing, ?_⟩
  · rw [exact_RecursiveCollapseEquation Omega a]
    exact laws.1
  · rw [exact_RecursiveCollapseEquation Omega a]
    exact laws.2.2

theorem exact_RecursiveCollapseUniqueness : RecursiveCollapseUniqueness := by
  intro Omega f equation
  funext a
  induction a using WellFoundedLT.induction with
  | _ a ih =>
    rw [equation a, exact_RecursiveCollapseEquation Omega a]
    congr 2
    funext b smaller
    exact ih b smaller

#print axioms exact_RecursiveCollapseEquation
#print axioms exact_RecursiveCollapseLaws
#print axioms exact_RecursiveCollapseUniqueness

end LogicLineages.PersistentMarking.Paper16OrdinalHullCollapseProofV1
