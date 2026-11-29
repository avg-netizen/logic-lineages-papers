module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageCoreTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameTargets

/-! The actual matrix preserves each original tag-six exchange alternative. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeAuxiliaryImageTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D exchangeProjection)
open Paper16AccessibilityMilestoneStructuralStackExchangeLambdaImageTargetsV1 (rawExchangeImage)

def OpenExchangeAuxiliaryImage : Prop :=
  ∀ (H : Program 2) (Dec : Program 1) (Bag : Program 2) (bound : Program 3)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (input depth dom dom' cod cod' f f' a a' mf mf' ma ma' : OTerm α),
    let X := exchangeProjection true H Dec Bag
    let source := auxiliaryTerm dom cod f a
    let target := auxiliaryTerm dom' cod' f' a'
    let out := auxiliaryTerm dom cod mf ma
    let out' := auxiliaryTerm dom' cod' mf' ma'
    G B Γ X (suc z) ![source,target] →
    D B Γ (matrixColumnReport true bound input depth f mf) →
    D B Γ (matrixColumnReport true bound input depth f' mf') →
    D B Γ (matrixColumnReport true bound input depth a ma) →
    D B Γ (matrixColumnReport true bound input depth a' ma') →
    (∀ (first : Bool) (Δ : List (Formula α)), (∀ p ∈ Γ, p ∈ Δ) →
      let x := if first then f else a
      let y := if first then f' else a'
      let x' := if first then mf else ma
      let y' := if first then mf' else ma'
      D B Δ (ltF (pairTerm x y) (pairTerm source target)) →
      G B Δ X (suc z) ![x,y] →
      D B Δ (matrixColumnReport true bound input depth x x') →
      D B Δ (matrixColumnReport true bound input depth y y') →
      D B Δ (rawExchangeImage X x' y')) →
    D B Γ (matrixColumnReport true bound input depth source out) ∧
    D B Γ (matrixColumnReport true bound input depth target out') ∧
    D B Γ (rawExchangeImage X out out')

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeAuxiliaryImageTargetsV2
