module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeTermImageStepTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeTermImageFrameProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeTermScopeTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeInductionScopeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageChoiceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmissionOpenProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOrdinaryImageProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedGrammarOrdinaryOwnTargets

/-! Follow the original ordinary physical operands through the raw matrix. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOrdinaryStepProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1 (matrixColumnReportRename)
open Paper16AccessibilityMilestoneStructuralStackAdmissionOpenProofV1 (exact_GuardOrdinary exact_GuardNumbered exact_GuardApplication)
open Paper16AccessibilityMilestoneStructuralStackExchangeMemoTargetsV2 (rawExchangeBag)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)
open Paper16AccessibilityMilestoneStructuralStackExchangeLambdaImageTargetsV1 (rawExchangeImage)
open Paper16AccessibilityMilestoneStructuralStackExchangeInductionTargetsV1
open Paper16AccessibilityMilestoneStructuralStackExchangeInductionScopeProofV1 (exact_PreviousExchangeImage)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
open Paper16AccessibilityMilestoneStructuralStackExchangeImageChoiceProofV1 (exact_ExchangeChooseMatrixPair)
open Paper16AccessibilityMilestoneStructuralStackExchangeTermImageStepTargetsV1
open Paper16AccessibilityMilestoneStructuralStackExchangeTermImageFrameProofV1 (packedEndpointRename termImageFrameRename)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
open NumberedWindowInternalCoverSelectedGrammarOrdinaryOwnTargets (ordinaryKey)
open Paper16AccessibilityMilestoneStructuralStackExchangeOrdinaryImageProofV1 (exact_OpenExchangeOrdinaryImage)

private theorem parentRename {β : Type} (h args : OTerm α) (j : α → β) :
    (ordinaryKey h args).relabel j = ordinaryKey (h.relabel j) (args.relabel j) :=
  packedEndpointRename 4 [h,args] j

theorem exact_ExchangeOrdinaryImageStep (P : ExchangeImagePrograms)
    (input depth h k args args' l r : OTerm α)
    (src : TermImageStepInput P B Γ input depth (ordinaryKey h args) (ordinaryKey k args') l r) :
    D B Γ (rawExchangeImage (imageExchange P true) l r) := by
  let goal := rawExchangeImage (imageExchange P true) l r
  apply exact_ExchangeChooseMatrixPair false P.bound input depth args args' goal
  intro β j Δ ml mr keep left right
  let a := args.relabel j
  let b := args'.relabel j
  let aHead := h.relabel j
  let bHead := k.relabel j
  let i := input.relabel j
  let d := depth.relabel j
  have here := termImageFrameRename j Δ keep src
  simp only [parentRename] at here
  obtain ⟨sleft⟩ := (exact_GuardOrdinary P.annotation P.type P.headSyntax (constantOne 1) B β Δ aHead a).mp here.leftSyntax
  obtain ⟨sright⟩ := (exact_GuardOrdinary P.annotation P.type P.headSyntax (constantOne 1) B β Δ bHead b).mp here.rightSyntax
  obtain ⟨lo,ro,success⟩ := exact_OpenExchangeOrdinaryImage P.head P.declaration P.bound
    B β Δ i d aHead bHead a b ml mr here.source left right
    (fun Ω across lower edge lRun rRun => exact_PreviousExchangeImage P false _ a b i d ml mr lower
      (exchangeImageKeep Ω across here.earlier)
      (exchangeImageKeep Ω across ⟨.conjunctionRight sleft⟩)
      (exchangeImageKeep Ω across ⟨.conjunctionRight sright⟩) edge lRun rRun)
  simp only [goal,exchangeImageResultRename]
  exact exact_ExchangeImageResult (imageExchange P true) true P.bound i d (ordinaryKey aHead a) (ordinaryKey bHead b)
    _ _ (l.relabel j) (r.relabel j) lo ro here.leftRun here.rightRun success

#print axioms exact_ExchangeOrdinaryImageStep

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOrdinaryStepProofV1
