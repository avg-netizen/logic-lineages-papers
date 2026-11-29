module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageCoreTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeListPartsTargetsV1

/-! The actual simultaneous matrix preserves each original sparse list exchange alternative. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeConsImageTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D exchangeProjection)
open Paper16AccessibilityMilestoneStructuralStackExchangeLambdaImageTargetsV1 (rawExchangeImage)

def OpenExchangeConsImage : Prop :=
  ∀ (H : Program 2) (Dec : Program 1) (Bag : Program 2) (bound : Program 3)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (input depth a b t u a' b' t' u' : OTerm α),
    let X := exchangeProjection true H Dec Bag
    let Y := exchangeProjection false H Dec Bag
    let left := rawCons a t
    let right := rawCons b u
    G B Γ Y (suc z) ![left,right] →
    D B Γ (matrixColumnReport true bound input depth a a') →
    D B Γ (matrixColumnReport true bound input depth b b') →
    D B Γ (matrixColumnReport false bound input depth t t') →
    D B Γ (matrixColumnReport false bound input depth u u') →
    (∀ (terms : Bool) (Δ : List (Formula α)),
      (∀ p ∈ Γ, p ∈ Δ) →
      let x := if terms then a else t
      let y := if terms then b else u
      let x' := if terms then a' else t'
      let y' := if terms then b' else u'
      D B Δ (ltF (pairTerm x y) (pairTerm left right)) →
      G B Δ (exchangeProjection terms H Dec Bag) (suc z) ![x,y] →
      D B Δ (matrixColumnReport terms bound input depth x x') →
      D B Δ (matrixColumnReport terms bound input depth y y') →
      D B Δ (rawExchangeImage (exchangeProjection terms H Dec Bag) x' y')) →
    D B Γ (matrixColumnReport false bound input depth left (rawCons a' t')) ∧
    D B Γ (matrixColumnReport false bound input depth right (rawCons b' u')) ∧
    D B Γ (rawExchangeImage Y (rawCons a' t') (rawCons b' u'))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeConsImageTargetsV2
