module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeTermImageStepTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeInductionScopeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeTermScopeTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalOrderSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalBetaDivisionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.GuardedSourceSyntaxProof

/-! Keep both original term endpoints and their observed image runs in the same scope. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeTermImageFrameProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc sucRelabel z zRelabel)
open ID1Completion.InternalOriginalOrderSyntaxProof (addRelabel)
open ID1Completion.InternalBetaDivisionSyntaxProof (mulRelabel)
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename packedBodyRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1 (matrixColumnReportRename)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)
open Paper16AccessibilityMilestoneStructuralStackExchangeInductionTargetsV1
open Paper16AccessibilityMilestoneStructuralStackExchangeTermScopeTargetsV1 (packedEndpoint)
open Paper16AccessibilityMilestoneStructuralStackExchangeInductionScopeProofV1
  (exchangeImageBelowRename exchangeImageMoveBelow)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
open Paper16AccessibilityMilestoneStructuralStackExchangeTermImageStepTargetsV1

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

theorem exchangePairRankRename {β : Type} (a b : OTerm α) (j : α → β) :
    (pairTerm a b).relabel j = pairTerm (a.relabel j) (b.relabel j) := by
  unfold pairTerm
  simp only [addRelabel, mulRelabel]

theorem packedEndpointRename {β : Type} (tag : Nat) (fields : List (OTerm α)) (j : α → β) :
    (packedEndpoint tag fields).relabel j = packedEndpoint tag (fields.map (fun f => f.relabel j)) := by
  unfold packedEndpoint
  rw [rawConsRename, numeralRename, packedBodyRename]

theorem termImageFrameRename {β : Type} {P : ExchangeImagePrograms}
    {input depth a b l r : OTerm α} (j : α → β) (Δ : List (Formula β))
    (retain : ∀ p ∈ Γ, p.relabel j ∈ Δ)
    (src : TermImageStepInput P B Γ input depth a b l r) :
    TermImageStepInput P B Δ (input.relabel j) (depth.relabel j)
      (a.relabel j) (b.relabel j) (l.relabel j) (r.relabel j) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [exchangeImageBelowRename, exchangePairRankRename] using exchangeImageFork j Δ retain src.earlier
  · simpa only [exchangeImageUnaryRename, sucRelabel, zRelabel] using exchangeImageFork j Δ retain src.leftSyntax
  · simpa only [exchangeImageUnaryRename, sucRelabel, zRelabel] using exchangeImageFork j Δ retain src.rightSyntax
  · simpa only [exchangeImageGraphRename, sucRelabel, zRelabel] using exchangeImageFork j Δ retain src.source
  · simpa only [matrixColumnReportRename] using exchangeImageFork j Δ retain src.leftRun
  · simpa only [matrixColumnReportRename] using exchangeImageFork j Δ retain src.rightRun

theorem termImageFrameTape {P : ExchangeImagePrograms} {input depth a b x y l r : OTerm α}
    (left : D B Γ (eqn a x)) (right : D B Γ (eqn b y))
    (src : TermImageStepInput P B Γ input depth a b l r) :
    TermImageStepInput P B Γ input depth x y l r :=
  ⟨exchangeImageMoveBelow P (pairTerm a b) (pairTerm x y) (exchangeImagePairEqual a b x y left right) src.earlier,
    exchangeImageUnaryTape (imageSyntax P true) a x (suc z) left src.leftSyntax,
    exchangeImageUnaryTape (imageSyntax P true) b y (suc z) right src.rightSyntax,
    exchangeImagePairTape (imageExchange P true) a b x y (suc z) left right src.source,
    exchangeImageColumnTape true P.bound input depth a x l left src.leftRun,
    exchangeImageColumnTape true P.bound input depth b y r right src.rightRun⟩

#print axioms termImageFrameRename
#print axioms termImageFrameTape

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeTermImageFrameProofV1
