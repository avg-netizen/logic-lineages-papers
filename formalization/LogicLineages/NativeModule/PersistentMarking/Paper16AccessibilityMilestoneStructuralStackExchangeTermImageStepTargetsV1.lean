module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeInductionTargetsV1

/-! The exact terms entering the original raw image induction. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeTermImageStepTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)
open Paper16AccessibilityMilestoneStructuralStackExchangeLambdaImageTargetsV1 (rawExchangeImage)
open Paper16AccessibilityMilestoneStructuralStackExchangeInductionTargetsV1

structure TermImageStepInput (P : ExchangeImagePrograms) (B : Positive (Fin 1)) {α : Type}
    (Γ : List (Formula α)) (input depth a b l r : OTerm α) : Prop where
  earlier : D B Γ (exchangeImageBelow P (pairTerm a b))
  leftSyntax : D B Γ (unary (imageSyntax P true) (suc z) a)
  rightSyntax : D B Γ (unary (imageSyntax P true) (suc z) b)
  source : G B Γ (imageExchange P true) (suc z) ![a,b]
  leftRun : D B Γ (matrixColumnReport true P.bound input depth a l)
  rightRun : D B Γ (matrixColumnReport true P.bound input depth b r)

def OpenExchangeTermImageStep : Prop :=
  ∀ (P : ExchangeImagePrograms) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (input depth a b l r : OTerm α),
    TermImageStepInput P B Γ input depth a b l r → D B Γ (rawExchangeImage (imageExchange P true) l r)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeTermImageStepTargetsV1
