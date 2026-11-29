module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledReductionTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledBaseProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledStructuralProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledAbsorptionProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledReductionSetupProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledInversionProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InfinitaryReductionProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InfinitaryDualProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InfinitaryDecompositionProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InfinitaryFormulaProofV1

public section
namespace LogicLineages.PersistentMarking.Paper16ID1ControlledReductionProofV1

open LogicLineages.OrdinalComparison.TerminationOrdering.PositiveArithmeticOperators
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryDecompositionTargetsV1
open Paper16ID1InfinitaryDualTargetsV1 Paper16ID1ControlledDerivationTargetsV1
open Paper16ID1ControlledArithmeticTargetsV1 Paper16ID1ControlledReductionTargetsV1
open Paper16ID1ControlledBaseProofV1 Paper16ID1ControlledStructuralProofV1
open Paper16ID1ControlledAbsorptionProofV1 Paper16ID1ControlledReductionSetupProofV1
open Paper16ID1ControlledInversionProofV1 Paper16ID1InfinitaryReductionProofV1
open Paper16ID1InfinitaryDualProofV1 Paper16ID1InfinitaryDecompositionProofV1
open Paper16ID1InfinitaryFormulaProofV1

theorem reduction_height_member {B H rho alpha beta Delta Gamma}
    (laws : SkolemLaws H) (arithmetic : ArithmeticHullLaws H) (p : InfFormula)
    (params : parameters p ⊆ H (sequentParameters Gamma)) (included : Delta ⊆ insert p Gamma)
    (leftHeight : alpha ∈ H (sequentParameters Delta))
    (right : ControlledDerivation B H rho beta (insert (dual p) Gamma)) :
    beta + alpha ∈ H (sequentParameters Gamma) := by
  have leftMem := drop_controlled_formula laws p Delta Gamma params included leftHeight
  have dualParams : parameters (dual p) ⊆ H (sequentParameters Gamma) := by rw [parameters_dual]; exact params
  have rightMem := drop_controlled_formula laws (dual p) _ Gamma dualParams Set.Subset.rfl
    (controlled_height_member right)
  exact arithmetic.add _ beta rightMem alpha leftMem

theorem controlled_disjunctive_reduce_from_subset (B : Positive (Fin 1)) (H : OrdinalOperator)
    (laws : SkolemLaws H) (arithmetic : ArithmeticHullLaws H) (rho : Ordinal.{0})
    (p : InfFormula) (disj : conjunctive p = false) (rankBound : rank p ≤ rho)
    (beta alpha : Ordinal.{0}) (Delta : Set InfFormula) (left : ControlledDerivation B H rho alpha Delta) :
    ∀ Gamma : Set InfFormula, Delta ⊆ insert p Gamma → parameters p ⊆ H (sequentParameters Gamma) →
      ControlledDerivation B H rho beta (insert (dual p) Gamma) →
      ControlledDerivation B H rho (beta + alpha) Gamma := by
  classical
  induction left with
  | conjunction q oldHeight member qConj heights below premises ih =>
    intro Gamma included paramsP right
    have different : q ≠ p := by intro equal; subst q; rw [disj] at qConj; cases qConj
    have inGamma : q ∈ Gamma := (Set.mem_insert_iff.mp (included member)).resolve_left different
    refine .conjunction q (reduction_height_member laws arithmetic p paramsP included oldHeight right)
      inGamma qConj (fun i => beta + heights i)
      (fun i => (add_lt_add_iff_left beta).mpr (below i)) ?_
    intro i
    exact ih i (insert (child B q i) Gamma) (insert_included included _)
      (paramsP.trans (laws.monotone (sequent_parameters_mono (Set.subset_insert _ _))))
      (controlled_weaken laws right (Set.insert_subset_insert (Set.subset_insert _ _)))
  | @disjunction alpha height Delta q oldHeight member qDisj j childParams below premise ih =>
    intro Gamma included paramsP right
    have newHeight := reduction_height_member laws arithmetic p paramsP included oldHeight right
    have drop := drop_controlled_formula laws p Delta Gamma paramsP included
    by_cases equal : q = p
    · subst q
      have reduced : ControlledDerivation B H rho (beta + height) (insert (child B p j) Gamma) :=
        ih (insert (child B p j) Gamma) (insert_included included _)
          (paramsP.trans (laws.monotone (sequent_parameters_mono (Set.subset_insert _ _))))
          (controlled_weaken laws right (Set.insert_subset_insert (Set.subset_insert _ _)))
      have dualConj : conjunctive (dual p) = true := by rw [exact_DualConjunctive, disj]; rfl
      have inverted := exact_ControlledInversion B H laws rho (dual p) dualConj
        ((dualIndex p).symm j) beta _ right
      rw [exact_DualChild, parameters_dual] at inverted
      have negative : ControlledDerivation B H rho beta (insert (dual (child B p j)) Gamma) := by
        have thinned : ControlledDerivation B (extend H (parameters p)) rho beta
            (insert (dual (child B p j)) Gamma) := controlled_weaken (extend_skolem laws (parameters p)) inverted (by
          intro q hq
          simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff] at hq ⊢
          tauto)
        exact exact_ControlledAbsorption B H laws (parameters p) rho beta _ thinned
          (paramsP.trans (laws.monotone (sequent_parameters_mono (Set.subset_insert _ _))))
      have rightBelow : beta < beta + alpha := by
        simpa only [add_zero] using (add_lt_add_iff_left beta).mpr
          (lt_of_le_of_lt (zero_le : 0 ≤ height) below)
      exact .cut (child B p j) newHeight (childParams.trans drop)
        ((exact_StrictChildRank B p j).trans_le rankBound)
        ((add_lt_add_iff_left beta).mpr below) rightBelow reduced negative
    · have inGamma : q ∈ Gamma := (Set.mem_insert_iff.mp (included member)).resolve_left equal
      exact .disjunction q newHeight inGamma qDisj j (childParams.trans drop)
        ((add_lt_add_iff_left beta).mpr below)
        (ih (insert (child B q j) Gamma) (insert_included included _)
          (paramsP.trans (laws.monotone (sequent_parameters_mono (Set.subset_insert _ _))))
          (controlled_weaken laws right (Set.insert_subset_insert (Set.subset_insert _ _))))
  | cut q oldHeight paramsQ cutBound leftBelow rightBelow left right ihLeft ihRight =>
    intro Gamma included paramsP opposite
    have newHeight := reduction_height_member laws arithmetic p paramsP included oldHeight opposite
    have drop := drop_controlled_formula laws p _ Gamma paramsP included
    exact .cut q newHeight (paramsQ.trans drop) cutBound
      ((add_lt_add_iff_left beta).mpr leftBelow) ((add_lt_add_iff_left beta).mpr rightBelow)
      (ihLeft (insert q Gamma) (insert_included included _)
        (paramsP.trans (laws.monotone (sequent_parameters_mono (Set.subset_insert _ _))))
        (controlled_weaken laws opposite (Set.insert_subset_insert (Set.subset_insert _ _))))
      (ihRight (insert (dual q) Gamma) (insert_included included _)
        (paramsP.trans (laws.monotone (sequent_parameters_mono (Set.subset_insert _ _))))
        (controlled_weaken laws opposite (Set.insert_subset_insert (Set.subset_insert _ _))))

theorem exact_ControlledDisjunctiveReduction : ControlledDisjunctiveReduction := by
  intro B H laws arithmetic rho p disj rankBound alpha beta Gamma params left right
  exact controlled_disjunctive_reduce_from_subset B H laws arithmetic rho p disj rankBound
    beta alpha _ left Gamma Set.Subset.rfl params right

theorem exact_ControlledCutReduction : ControlledCutReduction := by
  intro B H laws arithmetic rho p rankBound alpha beta Gamma params left right
  have alphaMem := drop_controlled_formula laws p _ Gamma params Set.Subset.rfl (controlled_height_member left)
  have dualParams : parameters (dual p) ⊆ H (sequentParameters Gamma) := by rw [parameters_dual]; exact params
  have betaMem := drop_controlled_formula laws (dual p) _ Gamma dualParams Set.Subset.rfl (controlled_height_member right)
  have maxMem := max_height_member (arithmetic.add _ alpha alphaMem beta betaMem)
    (arithmetic.add _ beta betaMem alpha alphaMem)
  cases kind : conjunctive p with
  | false =>
    exact exact_ControlledStructural B H H laws (fun _ => Set.Subset.rfl) rho rho _ _ Gamma Gamma
      (exact_ControlledDisjunctiveReduction B H laws arithmetic rho p kind rankBound alpha beta Gamma params left right)
      le_rfl (le_max_right _ _) Set.Subset.rfl maxMem
  | true =>
    have dualKind : conjunctive (dual p) = false := by rw [exact_DualConjunctive, kind]; rfl
    have dualRank : rank (dual p) ≤ rho := by rw [exact_DualRank]; exact rankBound
    have left' : ControlledDerivation B H rho alpha (insert (dual (dual p)) Gamma) := by
      rw [exact_DualInvolution]; exact left
    exact exact_ControlledStructural B H H laws (fun _ => Set.Subset.rfl) rho rho _ _ Gamma Gamma
      (exact_ControlledDisjunctiveReduction B H laws arithmetic rho (dual p) dualKind dualRank beta alpha Gamma dualParams right left')
      le_rfl (le_max_left _ _) Set.Subset.rfl maxMem

#print axioms exact_ControlledDisjunctiveReduction
#print axioms exact_ControlledCutReduction

end LogicLineages.PersistentMarking.Paper16ID1ControlledReductionProofV1
