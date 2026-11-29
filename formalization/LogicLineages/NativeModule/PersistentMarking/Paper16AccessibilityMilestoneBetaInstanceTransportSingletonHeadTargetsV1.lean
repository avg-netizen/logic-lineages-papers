module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonArgsTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNumberedLayerTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNamedLeavesTargets

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonHeadTargetsV1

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

def MatrixOrdinaryAtTape : Prop :=
  ∀ (bound : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (prior old input depth head args childTerm childArgs : OTerm α),
    let R := singletonMatrixStage bound
    let raw := namedTerm 4 head args
    D B Γ (eqn (suc prior) (pairTerm depth raw)) →
    D B Γ (contextualTable R old input prior) →
    D B Γ (programGraph (selectedContextMemo R) (rawCons childTerm childArgs) ![input,depth,args]) →
    D B Γ (programGraph (matrixRoute (matrixTermCases bound)) (namedTerm 4 head childArgs)
      ![prior,old,input,z])

def MatrixNumberedAtTape : Prop :=
  ∀ (bound : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (prior old input depth head ty i left right leftTerm leftArgs rightTerm rightArgs : OTerm α),
    let R := singletonMatrixStage bound
    let raw := numberedTerm head ty i left right
    D B Γ (eqn (suc prior) (pairTerm depth raw)) →
    D B Γ (contextualTable R old input prior) →
    D B Γ (programGraph (selectedContextMemo R) (rawCons leftTerm leftArgs) ![input,depth,left]) →
    D B Γ (programGraph (selectedContextMemo R) (rawCons rightTerm rightArgs) ![input,depth,right]) →
    D B Γ (programGraph (matrixRoute (matrixTermCases bound)) (numberedTerm head ty i leftArgs rightArgs)
      ![prior,old,input,z])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonHeadTargetsV1
