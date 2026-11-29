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
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeNumberedImageProofV2
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNumberedLayerTargets

/-! Follow the original numbered physical operands through the raw matrix. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeNumberedStepProofV1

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
open NumberedWindowInternalCoverNumberedLayerTargets (numberedTerm)
open Paper16AccessibilityMilestoneStructuralStackExchangeNumberedImageProofV2 (exact_OpenExchangeNumberedImage)

private theorem parentRename {β : Type} (h ty stamp bs es : OTerm α) (j : α → β) :
    (numberedTerm h ty stamp bs es).relabel j = numberedTerm (h.relabel j) (ty.relabel j) (stamp.relabel j) (bs.relabel j) (es.relabel j) :=
  packedEndpointRename 5 [h,ty,stamp,bs,es] j

theorem exact_ExchangeNumberedImageStep (P : ExchangeImagePrograms)
    (input depth h ty stamp bs es k ty' stamp' bs' es' l r : OTerm α)
    (src : TermImageStepInput P B Γ input depth (numberedTerm h ty stamp bs es) (numberedTerm k ty' stamp' bs' es') l r) :
    D B Γ (rawExchangeImage (imageExchange P true) l r) := by
  let goal := rawExchangeImage (imageExchange P true) l r
  apply exact_ExchangeChooseMatrixPair false P.bound input depth bs bs' goal
  intro β j Δ firstL firstR keep leftRun rightRun
  apply exact_ExchangeChooseMatrixPair false P.bound (input.relabel j) (depth.relabel j)
    (es.relabel j) (es'.relabel j) (goal.relabel j)
  intro γ q Θ secondL secondR stay runL runR
  let m := q ∘ j
  have all : ∀ p ∈ Γ, p.relabel m ∈ Θ := by
    intro p hp
    exact (formulaRelabelComposition j q p) ▸ stay (p.relabel j) (keep p hp)
  let i := input.relabel m
  let d := depth.relabel m
  let headL := h.relabel m
  let headR := k.relabel m
  let typeL := ty.relabel m
  let typeR := ty'.relabel m
  let stampL := stamp.relabel m
  let stampR := stamp'.relabel m
  let baseL := bs.relabel m
  let baseR := bs'.relabel m
  let extraL := es.relabel m
  let extraR := es'.relabel m
  have here := termImageFrameRename m Θ all src
  simp only [parentRename] at here
  obtain ⟨sleft⟩ := (exact_GuardNumbered P.annotation P.type P.headSyntax (constantOne 1)
    B γ Θ headL typeL stampL baseL extraL).mp here.leftSyntax
  obtain ⟨sright⟩ := (exact_GuardNumbered P.annotation P.type P.headSyntax (constantOne 1)
    B γ Θ headR typeR stampR baseR extraR).mp here.rightSyntax
  have liftL := exchangeImageFork q Θ stay leftRun
  have liftR := exchangeImageFork q Θ stay rightRun
  simp only [matrixColumnReportRename,Term.relabel_relabel] at liftL liftR
  have matL : D B Θ (matrixColumnReport false P.bound i d extraL secondL) := by
    simpa only [i,d,extraL,m,Term.relabel_relabel] using runL
  have matR : D B Θ (matrixColumnReport false P.bound i d extraR secondR) := by
    simpa only [i,d,extraR,m,Term.relabel_relabel] using runR
  obtain ⟨lo,ro,success⟩ := exact_OpenExchangeNumberedImage P.head P.declaration P.bound
    B γ Θ i d headL headR typeL typeR stampL stampR baseL baseR extraL extraR
    (firstL.relabel q) (firstR.relabel q) secondL secondR here.source liftL liftR matL matR
    (fun first Ω across lower edge mLeft mRight => by
      have earlier := exchangeImageKeep Ω across here.earlier
      cases first
      · exact exact_PreviousExchangeImage P false _ extraL extraR i d secondL secondR lower earlier
          (exchangeImageKeep Ω across ⟨.conjunctionRight (.conjunctionRight (.conjunctionRight sleft))⟩)
          (exchangeImageKeep Ω across ⟨.conjunctionRight (.conjunctionRight (.conjunctionRight sright))⟩) edge mLeft mRight
      · exact exact_PreviousExchangeImage P false _ baseL baseR i d
          (firstL.relabel q) (firstR.relabel q) lower earlier
          (exchangeImageKeep Ω across ⟨.conjunctionLeft (.conjunctionRight (.conjunctionRight sleft))⟩)
          (exchangeImageKeep Ω across ⟨.conjunctionLeft (.conjunctionRight (.conjunctionRight sright))⟩) edge mLeft mRight)
  simp only [formulaRelabelComposition,goal,exchangeImageResultRename,Term.relabel_relabel]
  exact exact_ExchangeImageResult (imageExchange P true) true P.bound i d
    (numberedTerm headL typeL stampL baseL extraL) (numberedTerm headR typeR stampR baseR extraR)
    _ _ (l.relabel m) (r.relabel m) lo ro here.leftRun here.rightRun success

#print axioms exact_ExchangeNumberedImageStep

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeNumberedStepProofV1
