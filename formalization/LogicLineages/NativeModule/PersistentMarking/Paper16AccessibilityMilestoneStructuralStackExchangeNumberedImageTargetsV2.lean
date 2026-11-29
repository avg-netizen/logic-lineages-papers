module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOrdinaryImageTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNumberedLayerTargets

/-! The numbered constructor's original head, base and extras alternatives preserve the matrix image. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeNumberedImageTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCoverNumberedLayerTargets (numberedTerm)
open NumberedWindowInternalSparsePair (pairTerm)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeMemoTargetsV2 (rawExchangeBag)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D exchangeProjection)
open Paper16AccessibilityMilestoneStructuralStackExchangeLambdaImageTargetsV1 (rawExchangeImage)

def OpenExchangeNumberedImage : Prop :=
  ∀ (H : Program 2) (Dec : Program 1) (bound : Program 3)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (input depth h k ty ty' mark mark' bs bs' es es' b b' e e' : OTerm α),
    let X := exchangeProjection true H Dec rawExchangeBag
    let Y := exchangeProjection false H Dec rawExchangeBag
    let source := numberedTerm h ty mark bs es
    let target := numberedTerm k ty' mark' bs' es'
    let out := numberedTerm h ty mark b e
    let out' := numberedTerm k ty' mark' b' e'
    G B Γ X (suc z) ![source,target] →
    D B Γ (matrixColumnReport false bound input depth bs b) →
    D B Γ (matrixColumnReport false bound input depth bs' b') →
    D B Γ (matrixColumnReport false bound input depth es e) →
    D B Γ (matrixColumnReport false bound input depth es' e') →
    (∀ (first : Bool) (Δ : List (Formula α)), (∀ p ∈ Γ, p ∈ Δ) →
      let x := if first then bs else es
      let y := if first then bs' else es'
      let x' := if first then b else e
      let y' := if first then b' else e'
      D B Δ (ltF (pairTerm x y) (pairTerm source target)) →
      G B Δ Y (suc z) ![x,y] →
      D B Δ (matrixColumnReport false bound input depth x x') →
      D B Δ (matrixColumnReport false bound input depth y y') →
      D B Δ (rawExchangeImage Y x' y')) →
    D B Γ (matrixColumnReport true bound input depth source out) ∧
    D B Γ (matrixColumnReport true bound input depth target out') ∧
    D B Γ (rawExchangeImage X out out')

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeNumberedImageTargetsV2
