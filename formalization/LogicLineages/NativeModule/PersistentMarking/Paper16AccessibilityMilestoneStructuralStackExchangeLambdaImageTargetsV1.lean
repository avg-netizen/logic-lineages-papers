module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeTermPartsTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverLambdaLayerTargets

/-! The original lambda exchange commutes with the actual raw matrix binder step. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeLambdaImageTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1 (singletonMatrixValue)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D exchangeProjection)

def SparseConsCongruence : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (h i t u : OTerm α),
    D B Γ (eqn h i) → D B Γ (eqn t u) → D B Γ (eqn (rawCons h t) (rawCons i u))

def rawExchangeImage {α : Type} (P : Program 2) (q r : OTerm α) : Formula α :=
  eqn q r ⊔ programGraph P (suc z) ![q,r]

def OpenExchangeLambdaImage : Prop :=
  ∀ (H : Program 2) (Dec : Program 1) (Bag : Program 2) (bound : Program 3)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (input depth dom dom' q r x y : OTerm α),
    let X := exchangeProjection true H Dec Bag
    let M := singletonMatrixValue bound
    let a := lambdaTerm dom q
    let b := lambdaTerm dom' r
    let l := lambdaTerm dom x
    let rr := lambdaTerm dom' y
    G B Γ X (suc z) ![a,b] →
    G B Γ M (suc x) ![input,suc depth,q] →
    G B Γ M (suc y) ![input,suc depth,r] →
    (D B Γ (ltF (pairTerm q r) (pairTerm a b)) →
      G B Γ X (suc z) ![q,r] →
      G B Γ M (suc x) ![input,suc depth,q] →
      G B Γ M (suc y) ![input,suc depth,r] →
      D B Γ (rawExchangeImage X x y)) →
    G B Γ M (suc l) ![input,depth,a] ∧
    G B Γ M (suc rr) ![input,depth,b] ∧
    D B Γ (rawExchangeImage X l rr)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeLambdaImageTargetsV1
