module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLambdaAtomExchangeTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBoundObservedMemoTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverLambdaLayerTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralRootDispatchOpenProof

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLambdaAtomObserverTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch constantZero)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open SourceComputabilityFormulaSupportProof (numeral)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z rawCons unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalLiteralAuxProfileObserversProof (unaryObserver)
open NumberedWindowInternalLiteralRoundObserverTargets (Preserves)
open NumberedWindowInternalLiteralPackedLeastOnProof (leastOnGraph)
open NumberedWindowInternalLiteralBiAuxBaseWindowLiftProof (joinedBiAuxBase)
open NumberedWindowInternalLiteralTypedMemoUnfoldingProof (recursiveTypedMemo)
open Paper16AccessibilityMilestoneStructuralStackBoundExchangeTargetsV1 (boundEdgeFront)
open Paper16AccessibilityMilestoneBetaInstanceTransportLambdaAtomExchangeTargetsV1

def lambdaAtomStamp (atom : AtomicBody) : Program 1 :=
  branch (lambdaAtomShape atom) (constantZero 1) .succ

def lambdaAtomObserver (atom : AtomicBody) : Program 3 := unaryObserver (lambdaAtomStamp atom)

def LambdaAtomLiteralShape : Prop :=
  ∀ (atom : AtomicBody) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (bind : OTerm α) (fields : List (OTerm α)),
    fields.length = atom.arity →
    D B Γ (unary (lambdaAtomShape atom) (suc z)
      (lambdaTerm bind (rawCons (numeral atom.tag) (packedBody fields))))

def SelectedMemoPreservesLambdaAtom : Prop :=
  ∀ (s : Settings) (atom : AtomicBody) (X base : Program 2) (T V TV M : Program 1),
    let Base := joinedBiAuxBase s (boundEdgeFront (lambdaAtomEdgeFront atom X)) base T V TV M
    Preserves (recursiveTypedMemo Base) (lambdaAtomObserver atom)

def OpenSelectedLambdaAtomIdentity : Prop :=
  ∀ (C : Program 3) (E : Program 4) (s : Settings) (atom : AtomicBody)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx ty raw result : OTerm α),
    Preserves E (lambdaAtomObserver atom) →
    D B Γ (unary (lambdaAtomShape atom) (suc z) raw) →
    D B Γ (leastOnGraph C E s ctx ty raw result) →
    D B Γ (eqn result raw)

/-- At an atomic-body canonical lambda, any reported representative
of its original least class has exactly the same raw code. -/
def OpenLambdaAtomClassIdentity : Prop :=
  ∀ (C : Program 3) (E : Program 4) (s : Settings) (atom : AtomicBody)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx ty seed selected : OTerm α),
    Preserves E (lambdaAtomObserver atom) →
    D B Γ (unary (lambdaAtomShape atom) (suc z) selected) →
    D B Γ (leastOnGraph C E s ctx ty seed selected) →
    D B Γ (eqn seed selected)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLambdaAtomObserverTargetsV2
