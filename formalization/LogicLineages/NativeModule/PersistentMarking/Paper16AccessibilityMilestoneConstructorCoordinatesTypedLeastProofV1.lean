module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderCasesProofV2
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceCalibrationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceNormalizationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphChoiceProof

/-! Open rules for least queries guarded by the actual raw typed window. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceBranchProof (successorBranchElim successorBranchIntro zeroBranchElim)
open ID1Completion.InternalAcceptanceCalibrationProof (evalBranch evalNormalize)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalAcceptanceNormalizationProof (normalizeAccept normalizeReject)
open ID1Completion.InternalControlGraphChoiceProof (excludedMiddle)
open ID1Completion.InternalControlGraphSupportProof (valueUnique)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open ID1Completion.InternalTagArithmeticSupportProof (sucNeZeroApply)
open LogicLineages.ComputabilityKnowledge GorbowPRProgram
open LogicLineages.ComputabilityKnowledge.GorbowVerifierNormalization (normalize)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderCasesProofV2 (stationaryCases)
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (hyp wk)

attribute [local irreducible] programGraph

theorem exact_GuardedChildLeastRows : GuardedChildLeastRows := by
  intro W L B α Γ xs k
  constructor
  · intro held
    let check := programGraph W (suc z) xs
    have good : Nonempty (Derivation B Γ check) := by
      apply stationaryCases ⟨excludedMiddle check⟩
      · exact hyp
      · have rejected : Nonempty (Derivation B (check.not :: Γ) check.not) := hyp
        have impossible := zeroBranchElim (normalize W) (constantZero 3) L (suc k)
          xs (normalizeReject W xs rejected) (wk held)
        obtain ⟨h⟩ := valueUnique (constantZero 3) (suc k) z xs impossible (constantZeroValue xs)
        exact ⟨Derivation.explosion (sucNeZeroApply h)⟩
    exact ⟨good, successorBranchElim (normalize W) (constantZero 3) L (suc k) z xs
      (normalizeAccept W xs good) held⟩
  · rintro ⟨typed, least⟩
    exact successorBranchIntro (normalize W) (constantZero 3) L (suc k) z xs
      (normalizeAccept W xs typed) least

theorem exact_GuardedChildLeastEvaluation (W L : Program 3) (xs : List.Vector Nat 3) :
    evaluate (guardedChildLeast W L) xs =
      if evaluate W xs = 1 then evaluate L xs else 0 := by
  rw [guardedChildLeast,evalBranch,evalNormalize]
  by_cases h : evaluate W xs = 1
  · simp [h]
  · simp [h,constantZero,evaluate]

#print axioms exact_GuardedChildLeastRows
#print axioms exact_GuardedChildLeastEvaluation

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastProofV1
