module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFocusTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneVisibleFrontSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenCellProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.SourceComputabilityCompletion.OriginalVariableDecoderEqualityProof

/-! Frozen target SHA-256 `37a665dba49ec3e6176f4f5ac4c2832d5448e0c6fd9294e2cc3fe01a7418807f`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFocusProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchElim successorBranchIntro successorBranchElim)
open ID1Completion.InternalControlGraphSupportProof (compositionValue valueUnique programRename)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalEqualityTestCompositionProof (equalityOfEqual)
open ID1Completion.SourceComputabilityCompletion.OriginalVariableDecoderEqualityProof (equalityReject)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalLessThanSupportProof (zeroConstantValue)
open ID1Completion.InternalTagArithmeticSupportProof (sucNeZeroApply)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z sucRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeProof (optionGraphCases)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldCell (cellHead cellTail)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusMembersTargetsV1 (focusChecked)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFocusTargetsV1
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (hyp wk)
open Paper16AccessibilityMilestoneVisibleFrontSupportV2 (byCases)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem vanish (Ann : Program 1) (xs : Fin 3 → OTerm α) (n : OTerm α)
    (guard : D B Γ (programGraph (focusTypeGuard Ann) z xs))
    (held : D B Γ (programGraph (typedFocus Ann) (suc n) xs)) :
    D B Γ (⊥ : Formula α) := by
  have empty := zeroBranchElim (focusTypeGuard Ann) (constantZero 3) focusChecked (suc n) xs guard held
  obtain ⟨bad⟩ := valueUnique (constantZero 3) (suc n) z xs empty (zeroConstantValue xs)
  exact ⟨sucNeZeroApply bad⟩

theorem exact_OpenTypedFocusErase : OpenTypedFocusErase := by
  intro Ann B α Γ xs n held
  apply optionGraphCases (focusTypeGuard Ann) xs (programGraph focusChecked (suc n) xs)
  · intro β j Δ keep absent
    rw [programRename,sucRelabel]
    have old := renameInto held j Δ keep
    rw [programRename,sucRelabel] at old
    obtain ⟨bad⟩ := vanish Ann (fun i => (xs i).relabel j) (n.relabel j) absent old
    exact ⟨Derivation.explosion bad⟩
  · intro β j Δ result keep present
    rw [programRename,sucRelabel]
    have old := renameInto held j Δ keep
    rw [programRename,sucRelabel] at old
    exact successorBranchElim (focusTypeGuard Ann) (constantZero 3) focusChecked
      (suc (n.relabel j)) result (fun i => (xs i).relabel j) present old

private theorem readAnnotation (Ann field : Program 1) (xs : Fin 3 → OTerm α)
    (packed term ty : OTerm α)
    (focus : D B Γ (programGraph focusChecked packed xs))
    (read : D B Γ (unary field term packed)) (annotation : D B Γ (unary Ann ty term)) :
    D B Γ (programGraph (focusAnnotation Ann field) ty xs) := by
  apply compositionValue Ann ![.composition field ![focusChecked] ] ty xs ![term] annotation
  intro i
  obtain rfl := Fin.eq_zero i
  change D B Γ (programGraph (.composition field ![focusChecked]) term xs)
  apply compositionValue field ![focusChecked] term xs ![packed] read
  intro j
  obtain rfl := Fin.eq_zero j
  exact focus

private theorem typeGuard (Ann : Program 1) (xs : Fin 3 → OTerm α) (a b τa τb out : OTerm α)
    (focus : D B Γ (programGraph focusChecked (rawCons a b) xs))
    (left : D B Γ (unary Ann τa a)) (right : D B Γ (unary Ann τb b))
    (compare : D B Γ (programGraph equalityTest out ![τa,τb])) :
    D B Γ (programGraph (focusTypeGuard Ann) out xs) := by
  obtain ⟨cell⟩ := canonicalCell (body := B) (Γ := Γ) a b
  have first := readAnnotation Ann cellHead xs (rawCons a b) a τa focus
    ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight cell)⟩ left
  have last := readAnnotation Ann cellTail xs (rawCons a b) b τb focus
    ⟨Derivation.conjunctionRight (Derivation.conjunctionRight cell)⟩ right
  exact compositionValue equalityTest ![focusAnnotation Ann cellHead,focusAnnotation Ann cellTail]
    out xs ![τa,τb] compare (fun i => Fin.cases first (Fin.cases last (fun i => Fin.elim0 i)) i)

theorem exact_OpenTypedFocusPair : OpenTypedFocusPair := by
  intro Ann B α Γ xs a b τa τb l r
  constructor
  · rintro ⟨focus,same⟩
    have guard := typeGuard Ann xs a b τa τb (suc z) focus l r (equalityOfEqual τa τb same)
    exact successorBranchIntro (focusTypeGuard Ann) (constantZero 3) focusChecked
      (rawCons a b) z xs guard focus
  · intro guarded
    let n := NumberedWindowInternalSparsePair.pairTerm a b
    have focus := exact_OpenTypedFocusErase Ann B α Γ xs n guarded
    refine ⟨focus,?_⟩
    let same := eqn τa τb
    apply byCases same
    · exact hyp
    · have no : D B (same.not :: Γ) same.not := hyp
      have guard := typeGuard Ann xs a b τa τb z (wk focus) (wk l) (wk r) (equalityReject τa τb no)
      obtain ⟨bad⟩ := vanish Ann xs n guard (wk guarded)
      exact ⟨Derivation.explosion bad⟩

#print axioms exact_OpenTypedFocusErase
#print axioms exact_OpenTypedFocusPair
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFocusProofV1
