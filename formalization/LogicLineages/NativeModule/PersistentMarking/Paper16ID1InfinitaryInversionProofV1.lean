module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InfinitaryInversionTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InfinitaryDerivationProofV1

public section
namespace LogicLineages.PersistentMarking.Paper16ID1InfinitaryInversionProofV1

open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryDecompositionTargetsV1
open Paper16ID1InfinitaryDerivationTargetsV1 Paper16ID1InfinitaryInversionTargetsV1
open Paper16ID1InfinitaryDerivationProofV1

theorem move_insert (p c x : InfFormula) (Gamma : Set InfFormula) :
    insert c ((insert x Gamma) \ {p}) ⊆ insert x (insert c (Gamma \ {p})) := by
  intro q hq
  simp only [Set.mem_insert_iff, Set.mem_diff, Set.mem_singleton_iff] at hq ⊢
  tauto

theorem repeat_insert (p c : InfFormula) (Gamma : Set InfFormula) :
    insert c ((insert c Gamma) \ {p}) ⊆ insert c (Gamma \ {p}) := by
  intro q hq
  simp only [Set.mem_insert_iff, Set.mem_diff, Set.mem_singleton_iff] at hq ⊢
  tauto

theorem exact_ConjunctiveInversion : ConjunctiveInversion := by
  classical
  intro B rho p conj i alpha Gamma derived
  induction derived with
  | conjunction q member qConj heights below premises ih =>
    by_cases equal : q = p
    · subst q
      have inverted := ih i
      have thinned := exact_InfinitaryWeakening B rho _ _ _ inverted
        (repeat_insert p (child B p i) _)
      exact exact_InfinitaryHeightMonotone B rho _ _ _ thinned (below i).le
    · refine .conjunction q (Set.mem_insert_of_mem _ ⟨member, equal⟩) qConj heights below ?_
      intro j
      exact exact_InfinitaryWeakening B rho _ _ _ (ih j) (move_insert p (child B p i) (child B q j) _)
  | disjunction q member qDisj j below premise ih =>
    have different : q ≠ p := by intro equal; subst q; rw [conj] at qDisj; cases qDisj
    exact .disjunction q (Set.mem_insert_of_mem _ ⟨member, different⟩) qDisj j below
      (exact_InfinitaryWeakening B rho _ _ _ ih (move_insert p (child B p i) (child B q j) _))
  | cut q cutBound leftBelow rightBelow left right ihLeft ihRight =>
    exact .cut q cutBound leftBelow rightBelow
      (exact_InfinitaryWeakening B rho _ _ _ ihLeft (move_insert p (child B p i) q _))
      (exact_InfinitaryWeakening B rho _ _ _ ihRight (move_insert p (child B p i) (dual q) _))

#print axioms exact_ConjunctiveInversion

end LogicLineages.PersistentMarking.Paper16ID1InfinitaryInversionProofV1
