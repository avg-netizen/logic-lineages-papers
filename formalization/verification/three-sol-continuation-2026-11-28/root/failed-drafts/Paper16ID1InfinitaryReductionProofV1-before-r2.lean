module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InfinitaryReductionTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InfinitaryInversionProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InfinitaryDerivationProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InfinitaryDualProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InfinitaryDecompositionProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InfinitaryFormulaProofV1

public section
namespace LogicLineages.PersistentMarking.Paper16ID1InfinitaryReductionProofV1

open LogicLineages.OrdinalComparison.TerminationOrdering.PositiveArithmeticOperators
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryDecompositionTargetsV1
open Paper16ID1InfinitaryDerivationTargetsV1 Paper16ID1InfinitaryDualTargetsV1
open Paper16ID1InfinitaryReductionTargetsV1
open Paper16ID1InfinitaryInversionProofV1 Paper16ID1InfinitaryDerivationProofV1
open Paper16ID1InfinitaryDualProofV1 Paper16ID1InfinitaryDecompositionProofV1
open Paper16ID1InfinitaryFormulaProofV1

theorem insert_included {p : InfFormula} {Delta Gamma : Set InfFormula}
    (included : Delta ⊆ insert p Gamma) (x : InfFormula) :
    insert x Delta ⊆ insert p (insert x Gamma) := by
  intro q hq
  rcases Set.mem_insert_iff.mp hq with equal | member
  · exact Set.mem_insert_of_mem _ (Set.mem_insert_iff.mpr (Or.inl equal))
  · rcases Set.mem_insert_iff.mp (included member) with equal | member
    · exact Set.mem_insert_iff.mpr (Or.inl equal)
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ member)

theorem disjunctive_reduce_from_subset (B : Positive (Fin 1)) (rho : Ordinal.{0})
    (p : InfFormula) (disj : conjunctive p = false) (rankBound : rank p ≤ rho)
    (beta alpha : Ordinal.{0}) (Delta : Set InfFormula) (left : InfDerivation B rho alpha Delta) :
    ∀ Gamma : Set InfFormula, Delta ⊆ insert p Gamma →
      InfDerivation B rho beta (insert (dual p) Gamma) → InfDerivation B rho (beta + alpha) Gamma := by
  classical
  induction left with
  | conjunction q member qConj heights below premises ih =>
    intro Gamma included right
    have different : q ≠ p := by intro equal; subst q; rw [disj] at qConj; cases qConj
    have inGamma : q ∈ Gamma := (Set.mem_insert_iff.mp (included member)).resolve_left different
    refine .conjunction q inGamma qConj (fun i => beta + heights i)
      (fun i => (add_lt_add_iff_left beta).mpr (below i)) ?_
    intro i
    exact ih i (insert (child B q i) Gamma) (insert_included included _)
      (exact_InfinitaryWeakening B rho _ _ _ right
        (Set.insert_subset_insert (Set.subset_insert _ _)))
  | @disjunction alpha height Delta q member qDisj j below premise ih =>
    intro Gamma included right
    by_cases equal : q = p
    · subst q
      have reduced : InfDerivation B rho (beta + height) (insert (child B p j) Gamma) :=
        ih (insert (child B p j) Gamma) (insert_included included _)
          (exact_InfinitaryWeakening B rho _ _ _ right
            (Set.insert_subset_insert (Set.subset_insert _ _)))
      have dualConj : conjunctive (dual p) = true := by rw [exact_DualConjunctive, disj]; rfl
      have inverted := exact_ConjunctiveInversion B rho (dual p) dualConj
        ((dualIndex p).symm j) beta _ right
      rw [exact_DualChild] at inverted
      have negative : InfDerivation B rho beta (insert (dual (child B p j)) Gamma) :=
        exact_InfinitaryWeakening B rho _ _ _ inverted (by
          intro q hq
          simp only [Set.mem_insert_iff, Set.mem_diff, Set.mem_singleton_iff] at hq ⊢
          tauto)
      have rightBelow : beta < beta + alpha := by
        simpa only [add_zero] using (add_lt_add_iff_left beta).mpr
          (lt_of_le_of_lt (Ordinal.zero_le : 0 ≤ height) below)
      exact .cut (child B p j) ((exact_StrictChildRank B p j).trans_le rankBound)
        ((add_lt_add_iff_left beta).mpr below) rightBelow reduced negative
    · have inGamma : q ∈ Gamma := (Set.mem_insert_iff.mp (included member)).resolve_left equal
      exact .disjunction q inGamma qDisj j ((add_lt_add_iff_left beta).mpr below)
        (ih (insert (child B q j) Gamma) (insert_included included _)
          (exact_InfinitaryWeakening B rho _ _ _ right
            (Set.insert_subset_insert (Set.subset_insert _ _))))
  | cut q cutBound leftBelow rightBelow left right ihLeft ihRight =>
    intro Gamma included opposite
    exact .cut q cutBound
      ((add_lt_add_iff_left beta).mpr leftBelow) ((add_lt_add_iff_left beta).mpr rightBelow)
      (ihLeft (insert q Gamma) (insert_included included _)
        (exact_InfinitaryWeakening B rho _ _ _ opposite
          (Set.insert_subset_insert (Set.subset_insert _ _))))
      (ihRight (insert (dual q) Gamma) (insert_included included _)
        (exact_InfinitaryWeakening B rho _ _ _ opposite
          (Set.insert_subset_insert (Set.subset_insert _ _))))

theorem exact_DisjunctiveReduction : DisjunctiveReduction := by
  intro B rho p disj rankBound alpha beta Gamma left right
  exact disjunctive_reduce_from_subset B rho p disj rankBound beta alpha _ left Gamma Set.Subset.rfl right

theorem exact_CutReduction : CutReduction := by
  intro B rho p rankBound alpha beta Gamma left right
  cases kind : conjunctive p with
  | false =>
    exact exact_InfinitaryHeightMonotone B rho _ _ _
      (exact_DisjunctiveReduction B rho p kind rankBound alpha beta Gamma left right)
      (le_max_right _ _)
  | true =>
    have dualKind : conjunctive (dual p) = false := by rw [exact_DualConjunctive, kind]; rfl
    have dualRank : rank (dual p) ≤ rho := by rw [exact_DualRank]; exact rankBound
    have left' : InfDerivation B rho alpha (insert (dual (dual p)) Gamma) := by
      rw [exact_DualInvolution]; exact left
    exact exact_InfinitaryHeightMonotone B rho _ _ _
      (exact_DisjunctiveReduction B rho (dual p) dualKind dualRank beta alpha Gamma right left')
      (le_max_left _ _)

#print axioms exact_DisjunctiveReduction
#print axioms exact_CutReduction

end LogicLineages.PersistentMarking.Paper16ID1InfinitaryReductionProofV1
