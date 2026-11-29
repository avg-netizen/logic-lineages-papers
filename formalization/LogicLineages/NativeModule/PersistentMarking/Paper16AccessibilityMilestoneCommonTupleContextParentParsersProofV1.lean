module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextParentParsersTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleActualConstructorArgsParserProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextArgsParserProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorSlotClassSyntaxProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralStrictImageRetapeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePassWindowSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextParentParsersProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z sucRelabel eqnRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePassWindowSyntaxProof (windowRename)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (parserRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalLiteralStrictImageRetapeProof (exact_OpenStrictRetapeTypeAndRaw)
open NumberedWindowInternalLiteralJoinedRawFunctionLiftProof (exact_OpenSelectedJoinedRawWindows)
open NumberedWindowInternalLiteralLambdaFrameProof (lambdaFallback)
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headOther)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFramesTargetsV1 (typedConstructorFrames)
open Paper16AccessibilityMilestoneCommonTupleConstructorSlotTargetsV1 (slotParent)
open Paper16AccessibilityMilestoneCommonTupleConstructorSlotClassSyntaxProofV1 (slotParentRename)
open Paper16AccessibilityMilestoneCommonTupleActualConstructorArgsParserProofV1 (exact_OpenActualConstructorArgsParser)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextArgsParserTargetsV1 (parserPresent)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextArgsParserProofV1 (exact_OpenGuardedArgsParserCases)
open Paper16AccessibilityMilestoneCommonTupleContextParentParsersTargetsV1
attribute [local irreducible] programGraph

set_option maxHeartbeats 1400000 in
theorem exact_OpenActualContextParentParsers : OpenActualContextParentParsers := by
  intro S K F Decl DA R TV HV fallback s Pl Tg base V Va baseM C Q leaf Ann old headers
    B α Γ numbered extra ctx ty q w r head written stamp fixed left right goal raw qShape rShape use
  have windows := exact_OpenSelectedJoinedRawWindows s base Tg V TV baseM leaf
    (lambdaFallback (headOther (typedConstructorFrames Ann))) ctx ty q w r raw
  have xWindow : D B Γ (windowAt Q ctx ty (slotParent numbered extra head written stamp fixed left)) :=
    exact_OpenStrictRetapeTypeAndRaw Q ctx ty ty q
      (slotParent numbered extra head written stamp fixed left) (suc z) ⟨refl ty⟩ qShape windows.1
  have yWindow : D B Γ (windowAt Q ctx ty (slotParent numbered extra head written stamp fixed right)) :=
    exact_OpenStrictRetapeTypeAndRaw Q ctx ty ty r
      (slotParent numbered extra head written stamp fixed right) (suc z) ⟨refl ty⟩ rShape windows.2
  have parserL := exact_OpenActualConstructorArgsParser S K F Decl DA R TV HV fallback headers
    B α Γ numbered extra ctx ty head written stamp fixed left xWindow
  have parserR := exact_OpenActualConstructorArgsParser S K F Decl DA R TV HV fallback headers
    B α Γ numbered extra ctx ty head written stamp fixed right yWindow
  apply exact_OpenGuardedArgsParserCases B α Γ left goal parserL
  intro β j Δ ls keep parsedLeft
  change D B Δ (parserGraph (suc ls) (left.relabel j)) at parsedLeft
  have rightHere := renameInto parserR j Δ keep
  simp only [parserPresent,unaryRename,sucRelabel,ID1Completion.InternalTagArithmeticSyntaxProof.zRelabel] at rightHere
  apply exact_OpenGuardedArgsParserCases B β Δ (right.relabel j) (goal.relabel j) rightHere
  intro γ k Ω rs stay parsedRight
  let m := k ∘ j
  have retained (f : Formula α) (mem : f ∈ Γ) : f.relabel m ∈ Ω := by
    simpa only [m,formulaRelabelComposition] using stay _ (keep f mem)
  have leftHere := renameInto parsedLeft k Ω stay
  simp only [parserRename,sucRelabel,Term.relabel_relabel] at leftHere
  change D B Ω (parserGraph (suc rs) ((right.relabel j).relabel k)) at parsedRight
  have xHere := renameInto xWindow m Ω retained
  have yHere := renameInto yWindow m Ω retained
  simp only [windowRename,slotParentRename] at xHere yHere
  have result := use γ m Ω (ls.relabel k) rs retained xHere yHere leftHere
    (by simpa only [m,Term.relabel_relabel] using parsedRight)
  simpa only [m,formulaRelabelComposition] using result

#print axioms exact_OpenActualContextParentParsers
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextParentParsersProofV1
