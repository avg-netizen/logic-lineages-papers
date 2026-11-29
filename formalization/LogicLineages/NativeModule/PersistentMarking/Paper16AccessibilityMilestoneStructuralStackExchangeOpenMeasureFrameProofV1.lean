module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureScopeProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeTermImageFrameProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1

/-! Retape the physical invariant without changing its raw exchange or measure. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureFrameProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z sucRelabel zRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
open Paper16AccessibilityMilestoneStructuralStackExchangeInductionTargetsV1
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureScopeProofV2
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureTargetsV2
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)
open Paper16AccessibilityMilestoneStructuralStackExchangeTermImageFrameProofV1 (exchangePairRankRename)

structure TermMeasureFrame (P : ExchangeImagePrograms) (F : Program 1)
    (B : Positive (Fin 1)) {α : Type} (Γ : List (Formula α)) (a b l r : OTerm α) : Prop where
  earlier : D B Γ (exchangeMeasureBelow P F (pairTerm a b))
  leftSyntax : D B Γ (unary (imageSyntax P true) (suc z) a)
  rightSyntax : D B Γ (unary (imageSyntax P true) (suc z) b)
  source : G B Γ (imageExchange P true) (suc z) ![a,b]
  leftMeasure : D B Γ (unary (physicalMeasure F true) l a)
  rightMeasure : D B Γ (unary (physicalMeasure F true) r b)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

theorem termMeasureFrameRename {β : Type} {P : ExchangeImagePrograms} {F : Program 1}
    {a b l r : OTerm α} (j : α → β) (Δ : List (Formula β)) (retain : ∀ p ∈ Γ, p.relabel j ∈ Δ)
    (s : TermMeasureFrame P F B Γ a b l r) :
    TermMeasureFrame P F B Δ (a.relabel j) (b.relabel j) (l.relabel j) (r.relabel j) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simpa only [exchangeMeasureBelowRename,exchangePairRankRename] using exchangeImageFork j Δ retain s.earlier
  · simpa only [exchangeImageUnaryRename,sucRelabel,zRelabel] using exchangeImageFork j Δ retain s.leftSyntax
  · simpa only [exchangeImageUnaryRename,sucRelabel,zRelabel] using exchangeImageFork j Δ retain s.rightSyntax
  · simpa only [exchangeImageGraphRename,sucRelabel,zRelabel] using exchangeImageFork j Δ retain s.source
  · simpa only [exchangeImageUnaryRename] using exchangeImageFork j Δ retain s.leftMeasure
  · simpa only [exchangeImageUnaryRename] using exchangeImageFork j Δ retain s.rightMeasure

theorem termMeasureFrameTape {P : ExchangeImagePrograms} {F : Program 1}
    {a b x y l r : OTerm α} (left : D B Γ (eqn a x)) (right : D B Γ (eqn b y))
    (s : TermMeasureFrame P F B Γ a b l r) : TermMeasureFrame P F B Γ x y l r :=
  ⟨exchangeMeasureMoveBelow P F (pairTerm a b) (pairTerm x y) (exchangeImagePairEqual a b x y left right) s.earlier,
    exchangeImageUnaryTape (imageSyntax P true) a x (suc z) left s.leftSyntax,
    exchangeImageUnaryTape (imageSyntax P true) b y (suc z) right s.rightSyntax,
    exchangeImagePairTape (imageExchange P true) a b x y (suc z) left right s.source,
    exchangeImageUnaryTape (physicalMeasure F true) a x l left s.leftMeasure,
    exchangeImageUnaryTape (physicalMeasure F true) b y r right s.rightMeasure⟩

#print axioms termMeasureFrameRename
#print axioms termMeasureFrameTape

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureFrameProofV1
