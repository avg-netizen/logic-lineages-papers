module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixStageValueTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNumberedLayerTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNamedLeavesTargets

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedHeadsTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z rawCons)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralTypedContextMemoProof (contextualTable selectedContextMemo)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalCoverNumberedLayerTargets (numberedTerm)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEmptyArgsTargetsV1 (matrixArgumentValue)

def MatrixProjectedOrdinaryAtTape : Prop :=
  ∀ (bound : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (prior old input depth head args childArgs : OTerm α),
    let R := singletonMatrixStage bound
    let raw := namedTerm 4 head args
    D B Γ (eqn (suc prior) (pairTerm depth raw)) →
    D B Γ (contextualTable R old input prior) →
    D B Γ (programGraph (matrixArgumentValue bound) childArgs ![input,depth,args]) →
    D B Γ (programGraph (matrixRoute (matrixTermCases bound)) (namedTerm 4 head childArgs)
      ![prior,old,input,z])

def MatrixProjectedNumberedAtTape : Prop :=
  ∀ (bound : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (prior old input depth head ty i left right leftArgs rightArgs : OTerm α),
    let R := singletonMatrixStage bound
    let raw := numberedTerm head ty i left right
    D B Γ (eqn (suc prior) (pairTerm depth raw)) →
    D B Γ (contextualTable R old input prior) →
    D B Γ (programGraph (matrixArgumentValue bound) leftArgs ![input,depth,left]) →
    D B Γ (programGraph (matrixArgumentValue bound) rightArgs ![input,depth,right]) →
    D B Γ (programGraph (matrixRoute (matrixTermCases bound)) (numberedTerm head ty i leftArgs rightArgs)
      ![prior,old,input,z])

def MatrixProjectedOrdinary : Prop :=
  ∀ (bound : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (input depth head args result : OTerm α),
    D B Γ (programGraph (matrixArgumentValue bound) result ![input,depth,args]) →
    D B Γ (programGraph (singletonMatrixValue bound) (suc (namedTerm 4 head result))
      ![input,depth,namedTerm 4 head args])

def MatrixProjectedNumbered : Prop :=
  ∀ (bound : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (input depth head ty i left right leftResult rightResult : OTerm α),
    D B Γ (programGraph (matrixArgumentValue bound) leftResult ![input,depth,left]) →
    D B Γ (programGraph (matrixArgumentValue bound) rightResult ![input,depth,right]) →
    D B Γ (programGraph (singletonMatrixValue bound)
      (suc (numberedTerm head ty i leftResult rightResult))
      ![input,depth,numberedTerm head ty i left right])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedHeadsTargetsV1
