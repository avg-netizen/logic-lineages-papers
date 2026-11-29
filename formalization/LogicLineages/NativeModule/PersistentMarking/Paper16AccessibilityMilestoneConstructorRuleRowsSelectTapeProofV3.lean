module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsSelectTapeTargetsV3
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderCasesProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceCalibrationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceNormalizationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphChoiceProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsSelectTapeProofV3

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchElim)
open ID1Completion.InternalAcceptanceCalibrationProof (evalBranch evalNormalize)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalAcceptanceNormalizationProof (normalizeReject)
open ID1Completion.InternalControlGraphChoiceProof (excludedMiddle)
open ID1Completion.InternalControlGraphSupportProof (valueUnique)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open ID1Completion.InternalTagArithmeticSupportProof (sucNeZeroApply)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (evaluate)
open LogicLineages.ComputabilityKnowledge.GorbowVerifierNormalization (normalize)
open Spine (ArrowPrefix)
open FinitePrefixProof (backward)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderCasesProofV2 (stationaryCases)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (hyp wk)
open Paper16AccessibilityMilestoneConstructorRuleRowsSelectTapeTargetsV3

attribute [local irreducible] programGraph

theorem exact_SelectRouteCoverage : SelectRouteCoverage := by
  intro K domains τ listed
  apply List.mem_flatMap.mpr
  refine ⟨ArrowPrefix domains τ, listed, ?_⟩
  cases domains with
  | nil => exact List.mem_cons_self
  | cons first rest => exact List.mem_cons_of_mem _ (backward (first :: rest) τ (by simp))

theorem exact_OpenSelectDispatch : OpenSelectDispatch := by
  intro i L G types Q H routes
  induction routes with
  | nil =>
    intro B α Γ xs goal accepted _
    have impossible := valueUnique (constantZero 5) (suc z) z xs accepted (constantZeroValue xs)
    obtain ⟨eq⟩ := impossible
    exact ⟨Derivation.explosion (sucNeZeroApply eq)⟩
  | cons pair routes ih =>
    obtain ⟨domains,τ⟩ := pair
    intro B α Γ xs goal accepted pick
    let p := selectRoute i L G types Q H domains τ
    let first := programGraph p (suc z) xs
    let next := selectBranches i L G types Q H routes
    apply stationaryCases ⟨excludedMiddle first⟩
    · exact pick domains τ List.mem_cons_self (first :: Γ)
        (fun f found => List.mem_cons_of_mem _ found) hyp
    · have absent : Nonempty (Derivation B (first.not :: Γ) first.not) := hyp
      have tail := zeroBranchElim (normalize p) next (constantOne 5) (suc z) xs
        (normalizeReject p xs absent) (wk accepted)
      apply ih B α (first.not :: Γ) xs goal tail
      intro ds result found Δ keep checked
      exact pick ds result (List.mem_cons_of_mem _ found) Δ
        (fun f held => keep f (List.mem_cons_of_mem _ held)) checked

theorem exact_NumericSelectDispatch : NumericSelectDispatch := by
  intro i L G types Q H routes
  induction routes with
  | nil => intro xs domains τ listed; cases listed
  | cons pair routes ih =>
    obtain ⟨first,result⟩ := pair
    intro xs domains τ listed valid
    rw [selectBranches,evalBranch,evalNormalize]
    have emit : evaluate (constantOne 5) xs = 1 := rfl
    by_cases head : evaluate (selectRoute i L G types Q H first result) xs = 1
    · simpa only [head,ite_true,Nat.one_ne_zero,ite_false] using emit
    · obtain same | found := List.mem_cons.mp listed
      · cases same
        exact (head valid).elim
      · simpa only [head,ite_false,ite_true] using ih xs domains τ found valid

#print axioms exact_SelectRouteCoverage
#print axioms exact_OpenSelectDispatch
#print axioms exact_NumericSelectDispatch

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsSelectTapeProofV3
