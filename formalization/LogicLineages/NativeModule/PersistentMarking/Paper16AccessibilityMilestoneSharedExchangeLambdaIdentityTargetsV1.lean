module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeLambdaAtomTargetsV2
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralPackedLeastOnProof

/-! The exact literal atomic-lambda identities for the shared structural
memo's original least relation. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeLambdaIdentityTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalLiteralPackedLeastOnProof (leastOnGraph)
open NumberedWindowInternalLiteralRoundObserverTargets (Preserves)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowScalarAlgorithm (Settings)
open Paper16AccessibilityMilestoneSharedExchangeLambdaAtomTargetsV2 (AtomicBody lambdaAtomShape lambdaAtomObserver)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)

def LambdaAtomLiteralShape : Prop :=
  ∀ (atom : AtomicBody) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (bind : OTerm α) (fields : List (OTerm α)),
    fields.length = atom.arity →
    D B Γ (unary (lambdaAtomShape atom) (suc z)
      (lambdaTerm bind (rawCons (numeral atom.tag) (packedBody fields))))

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

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeLambdaIdentityTargetsV1
