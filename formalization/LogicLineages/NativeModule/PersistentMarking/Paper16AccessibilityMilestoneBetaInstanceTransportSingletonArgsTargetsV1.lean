module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonLookupTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonRankTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonArgsTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z rawCons)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralTypedContextMemoProof (contextualTable selectedContextMemo)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1

def MatrixEarlierParts : Prop :=
  ∀ (R depthProgram rawProgram : Program 4) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (prior old input depth raw term args : OTerm α),
    let tape : Fin 4 → OTerm α := ![prior,old,input,z]
    D B Γ (contextualTable R old input prior) →
    D B Γ (ltF (pairTerm depth raw) (suc prior)) →
    D B Γ (programGraph depthProgram depth tape) →
    D B Γ (programGraph rawProgram raw tape) →
    D B Γ (programGraph (selectedContextMemo R) (rawCons term args) ![input,depth,raw]) →
    D B Γ (programGraph (matrixChildTerm depthProgram rawProgram) term tape) ∧
      D B Γ (programGraph (matrixChildArgs depthProgram rawProgram) args tape)

def MatrixArgsAtEmptyTape : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (prior old input depth : OTerm α),
    D B Γ (eqn (suc prior) (pairTerm depth z)) →
    D B Γ (programGraph matrixArgs z ![prior,old,input,z])

def MatrixArgsAtConsTape : Prop :=
  ∀ (bound : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (prior old input depth head tail headTerm headArgs tailTerm tailArgs : OTerm α),
    let R := singletonMatrixStage bound
    D B Γ (eqn (suc prior) (pairTerm depth (rawCons head tail))) →
    D B Γ (contextualTable R old input prior) →
    D B Γ (programGraph (selectedContextMemo R) (rawCons headTerm headArgs) ![input,depth,head]) →
    D B Γ (programGraph (selectedContextMemo R) (rawCons tailTerm tailArgs) ![input,depth,tail]) →
    D B Γ (programGraph matrixArgs (rawCons headTerm tailArgs) ![prior,old,input,z])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonArgsTargetsV1
