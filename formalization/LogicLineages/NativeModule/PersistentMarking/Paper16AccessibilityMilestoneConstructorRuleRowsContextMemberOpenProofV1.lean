module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextMemberOpenTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusMembersOpenProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneVisibleFrontSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalBoundedDescentNormalizerStepSupportProof

/-! Frozen target SHA-256 `164c45c88fadd65235617e5bfd810d95317c93a15743aa2cc14c34c16ee2bcae`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextMemberOpenProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchElim successorBranchElim)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover programCompositionCases)
open ID1Completion.InternalBoundedDescentNormalizerStepSupportProof (conjunctionReject)
open ID1Completion.InternalControlGraphSupportProof (valueUnique compositionValue programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (sucNeZeroApply)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalSparseFieldCell (cellHead cellTail)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusMembersOpenProofV1
  (exact_OpenFocusCheckedMembers)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusMembersTargetsV1
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusTargetsV1 (contextFocus)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextMemberFramesTargetsV1 (pairedWith)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextMemberOpenTargetsV1
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsLiteralTargetsV1 (nonzeroBit)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (hyp wk)
open Paper16AccessibilityMilestoneVisibleFrontSupportV2 (byCases)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem eraseMemberCheck (xs : Fin 3 → OTerm α) (n : OTerm α)
    (held : D B Γ (programGraph (branch focusBothMembers (constantZero 3) contextFocus) (suc n) xs)) :
    D B Γ (programGraph contextFocus (suc n) xs) := by
  let good := bit focusBothMembers xs
  apply byCases good
  · exact successorBranchElim focusBothMembers (constantZero 3) contextFocus (suc n) z xs
      (show D B (good :: Γ) good from hyp) (wk held)
  · have failed := conjunctionReject (focusMember 1 cellHead) (focusMember 2 cellTail) xs
      (show D B (good.not :: Γ) good.not from hyp)
    have impossible := zeroBranchElim focusBothMembers (constantZero 3) contextFocus (suc n) xs
      failed (wk held)
    obtain ⟨eq⟩ := valueUnique (constantZero 3) (suc n) z xs impossible (constantZeroValue xs)
    exact ⟨Derivation.explosion (sucNeZeroApply eq)⟩

theorem exact_OpenCheckedFocusErase : OpenCheckedFocusErase := by
  intro B α Γ xs n held
  let decoded := bit focusDecodable xs
  let checked := branch focusBothMembers (constantZero 3) contextFocus
  apply byCases decoded
  · exact eraseMemberCheck xs n
      (successorBranchElim focusDecodable contextFocus checked (suc n) z xs
        (show D B (decoded :: Γ) decoded from hyp) (wk held))
  · have failed := conjunctionReject (nonzeroBit (focusParse 1)) (nonzeroBit (focusParse 2)) xs
      (show D B (decoded.not :: Γ) decoded.not from hyp)
    exact zeroBranchElim focusDecodable contextFocus checked (suc n) xs failed (wk held)

theorem exact_OpenCheckedPairErase : OpenCheckedPairErase := by
  intro slot B α Γ q w r n held
  let fields := ![frameSlot 0 1,frameSlot slot 0,frameSlot slot 2]
  apply programCompositionCases focusChecked fields (suc n) ![q,w,r] _ held
  intro β j ys Δ keep reported values
  simp only [programRename,tripleInputsRename,sucRelabel]
  simp only [sucRelabel] at reported
  exact compositionValue contextFocus fields (suc (n.relabel j)) ![q.relabel j,w.relabel j,r.relabel j] ys
    (exact_OpenCheckedFocusErase B β Δ ys (n.relabel j) reported)
    (by intro i; simpa only [tripleInputsRename] using values i)

theorem exact_OpenCheckedPairMembers : OpenCheckedPairMembers := by
  intro slot B α Γ q w r index qs rs left right a b indexRead sourceRead targetRead parsedL parsedR held
  have focus := compositionRecover focusChecked ![frameSlot 0 1,frameSlot slot 0,frameSlot slot 2]
    (NumberedWindowInternalSparsePathEnvelopeTargets.rawCons a b) ![q,w,r] ![index,qs,rs] held
    (fun i => Fin.cases indexRead (Fin.cases sourceRead (Fin.cases targetRead (fun j => Fin.elim0 j))) i)
  exact (exact_OpenFocusCheckedMembers B α Γ index qs rs left right a b parsedL parsedR focus).2

#print axioms exact_OpenCheckedFocusErase
#print axioms exact_OpenCheckedPairErase
#print axioms exact_OpenCheckedPairMembers

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextMemberOpenProofV1
