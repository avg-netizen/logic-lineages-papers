module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsLabelReductTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsArgumentTransferProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsLabelUseProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsNeutralProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderCasesProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderReadProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof

/-! Both source-label branches use the same actual target-argument and
smaller-constructor premises on the installed presentation. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsLabelReductProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalAcceptanceBranchProof (successorBranchIntro)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open ID1Completion.SourcePresentation (sourceBody)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalDirectCoreTargets (dCore)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalNeutralFactsTargets (D atom)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowOriginalComputabilityFormulaTargets (formulaType)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (scratchBag)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderCasesProofV2 (conjunctReport)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderReadProofV2 (atEndpointRecover)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (lexBelow)
open Paper16AccessibilityMilestoneConstructorRuleRowsArgumentTransferProofV1
  (exact_ScratchArgumentTransfer exact_ArgumentComputabilityTransfer)
open Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelTargetsV2
open Paper16AccessibilityMilestoneConstructorRuleRowsLabelReductTargetsV1
open Paper16AccessibilityMilestoneConstructorRuleRowsLabelUseProofV1 (exact_EarlierFromLabelGate)
open Paper16AccessibilityMilestoneConstructorRuleRowsNeutralProofV1 (exact_EarlierConstructorComputable)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andL andR)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (argumentOf argumentsOn computableOn)
open Paper16AccessibilityMilestoneTypedRowsTargetsV2 (windowApp)

attribute [local irreducible] programGraph

theorem exact_LabelReductFromCanonicalGate : LabelReductFromCanonicalGate := by
  intro S K W A c P Q slotLeast bf ef τ listed headEq argumentEq orderEq α Γ y x
    carrier typed args smaller held
  let B := sourceBody A.presentation c
  let types := K.map encodeTy
  let d := dCore A.scalar A.path permutation
  let sameBase := compareValues equalityTest (scratchBag A.scalar slotLeast types false)
  let sameExtras := compareValues equalityTest (scratchBag A.scalar slotLeast types true)
  let emptyExtras := atEndpoint (emptyScratchTest (scratchBag A.scalar slotLeast types true)) 0
  have finish (earlier : D A.presentation c Γ (Accepted (expectedLabelEarlier Q) y x))
      (base : D A.presentation c Γ (Accepted sameBase y x))
      (extra : D A.presentation c Γ (Accepted sameExtras y x) ∨
        D A.presentation c Γ (Accepted emptyExtras y x)) :
      D A.presentation c Γ (computableOn A τ y) := by
    have reductArgs : D A.presentation c Γ (argumentsOn A P y) := by
      apply exact_ArgumentComputabilityTransfer (windowApp A) (chosenH A.probes W) P (K.map formulaType)
        B α Γ y x args
      intro β j Δ a keep targetArg
      have base' := renameInto base j Δ keep
      simp only [Accepted,programRename,sucRelabel,zRelabel,binaryInputsRename] at base'
      have extra' : D A.presentation c Δ (Accepted sameExtras (y.relabel j) (x.relabel j)) ∨
          D A.presentation c Δ (Accepted emptyExtras (y.relabel j) (x.relabel j)) := by
        rcases extra with same | empty
        · left
          simpa only [Accepted,programRename,sucRelabel,zRelabel,binaryInputsRename] using renameInto same j Δ keep
        · right
          simpa only [Accepted,programRename,sucRelabel,zRelabel,binaryInputsRename] using renameInto empty j Δ keep
      simp only [argumentOf,argumentEq] at targetArg ⊢
      exact exact_ScratchArgumentTransfer A.scalar slotLeast types B β Δ
        (y.relabel j) (x.relabel j) a base' extra' targetArg
    have below : D A.presentation c Γ (lexBelow Q y x) := by
      simpa only [lexBelow,orderEq,Accepted] using exact_EarlierFromLabelGate Q d bf ef B α Γ y x earlier
    have triple := conjunctReport (rankSame Q) (conjunction (baseSame Q) labelEarlier) y x earlier
    have label := conjunctReport (baseSame Q) labelEarlier y x (andR triple)
    let oldNumbered := conjunction (atEndpoint numberedHeader 1) (compareValues
      ID1Completion.InternalLessThan.ltTest finiteLabelValue)
    have headBit := conjunctReport (atEndpoint numberedHeader 0)
      (either (atEndpoint ordinaryHeader 1) oldNumbered) y x (andR label)
    have numbered := atEndpointRecover numberedHeader 0 ![y,x] (suc z) (andL headBit)
    have head : D A.presentation c Γ (atom P.head y) := by
      rw [headEq]
      exact successorBranchIntro numberedHeader ordinaryHeader (literal 1 1)
        (suc z) z ![y] numbered (literalGraph 1 ![y])
    exact exact_EarlierConstructorComputable S K W A c P Q τ listed α Γ x y
      smaller carrier head reductArgs below typed
  rcases held with mark | lower
  · have pair := conjunctReport (expectedLabelEarlier Q) (conjunction sameBase emptyExtras) y x mark
    have scratch := conjunctReport sameBase emptyExtras y x (andR pair)
    exact finish (andL pair) (andL scratch) (Or.inr (andR scratch))
  · have pair := conjunctReport (expectedLabelEarlier Q) (conjunction sameBase sameExtras) y x lower
    have scratch := conjunctReport sameBase sameExtras y x (andR pair)
    exact finish (andL pair) (andL scratch) (Or.inl (andR scratch))

#print axioms exact_LabelReductFromCanonicalGate

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsLabelReductProofV1
