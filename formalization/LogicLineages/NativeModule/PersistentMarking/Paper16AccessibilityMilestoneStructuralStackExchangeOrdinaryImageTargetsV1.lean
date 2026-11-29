module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeBagImageTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageCoreTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNamedLeavesTargets

/-! The ordinary constructor's two original exchange branches commute with its actual raw matrix. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOrdinaryImageTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalSparsePair (pairTerm)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeMemoTargetsV2 (rawExchangeBag)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D exchangeProjection)
open Paper16AccessibilityMilestoneStructuralStackExchangeLambdaImageTargetsV1 (rawExchangeImage)

def OpenExchangeOrdinaryImage : Prop :=
  ∀ (H : Program 2) (Dec : Program 1) (bound : Program 3)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (input depth head head' args args' l r : OTerm α),
    let X := exchangeProjection true H Dec rawExchangeBag
    let Y := exchangeProjection false H Dec rawExchangeBag
    let source := namedTerm 4 head args
    let target := namedTerm 4 head' args'
    let out := namedTerm 4 head l
    let out' := namedTerm 4 head' r
    G B Γ X (suc z) ![source,target] →
    D B Γ (matrixColumnReport false bound input depth args l) →
    D B Γ (matrixColumnReport false bound input depth args' r) →
    (∀ (Δ : List (Formula α)), (∀ p ∈ Γ, p ∈ Δ) →
      D B Δ (ltF (pairTerm args args') (pairTerm source target)) →
      G B Δ Y (suc z) ![args,args'] →
      D B Δ (matrixColumnReport false bound input depth args l) →
      D B Δ (matrixColumnReport false bound input depth args' r) →
      D B Δ (rawExchangeImage Y l r)) →
    D B Γ (matrixColumnReport true bound input depth source out) ∧
    D B Γ (matrixColumnReport true bound input depth target out') ∧ D B Γ (rawExchangeImage X out out')

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOrdinaryImageTargetsV1
