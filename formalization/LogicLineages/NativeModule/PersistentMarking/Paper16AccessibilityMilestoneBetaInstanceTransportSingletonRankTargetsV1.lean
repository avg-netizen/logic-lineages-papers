module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeKeyTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverLambdaLayerTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralRootDispatchOpenProof

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonRankTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowPairAlgorithm (pair)
open NumberedWindowFieldAlgorithm (packNode)

def SingletonMatrixRank : Prop :=
  (∀ depth child parent : Nat, child < parent → pair depth child < pair depth parent) ∧
  (∀ depth domain child : Nat, pair (depth + 1) child < pair depth (packNode 2 [domain,child]))

def OpenSingletonMatrixRank : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)),
    (∀ depth child parent : OTerm α,
      D B Γ (ltF child parent) → D B Γ (ltF (pairTerm depth child) (pairTerm depth parent))) ∧
    (∀ depth domain child : OTerm α,
      D B Γ (ltF (pairTerm (suc depth) child) (pairTerm depth (lambdaTerm domain child))))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonRankTargetsV1
