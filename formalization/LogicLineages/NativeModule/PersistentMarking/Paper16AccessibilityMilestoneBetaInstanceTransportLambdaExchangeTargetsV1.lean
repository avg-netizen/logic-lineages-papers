module

public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScalarEdgeTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverLambdaLexicalWindowTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeMemoStepTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralRootDispatchOpenProof

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLambdaExchangeTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open ID1Completion.InternalAcceptance (branch conjunction)
open ID1Completion.InternalEqualityTest (equalityTest)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowFieldAlgorithm (packNode unpackNode)
open NumberedWindowExchangeAtoms (HeadPairs)
open NumberedWindowExchangeAlgorithm (bits)
open NumberedWindowSyntaxAlgorithm (syntaxBits)
open NumberedWindowInternalAuxExchangeMemoStepTargets (unaryAfter binaryAfter)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalSparsePathEnvelope (field)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z unary)
open NumberedWindowInternalSparseScalarEdgeTargets (ActualTermExchange)
open NumberedWindowInternalSparseTypedRawTargets (ActualRawSyntax)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)

def lambdaExchangeAt (P : Program 1) (i : Fin 2) : Program 2 :=
  unaryAfter P (.projection i)

def lambdaExchangeBinders : Program 2 :=
  binaryAfter equalityTest (lambdaExchangeAt (field 0) 0) (lambdaExchangeAt (field 0) 1)

def lambdaExchangeBodies (X : Program 2) : Program 2 :=
  binaryAfter X (lambdaExchangeAt (field 1) 0) (lambdaExchangeAt (field 1) 1)

def lambdaExchangeActive (X : Program 2) (V : Program 1) : Program 2 :=
  conjunction (lambdaExchangeAt (header 2 2) 1)
    (conjunction (lambdaExchangeAt V 0) (conjunction (lambdaExchangeAt V 1)
      (conjunction lambdaExchangeBinders (lambdaExchangeBodies X))))

/-- Expose the original tag-two recurrence on its actual fields.
Each endpoint keeps its original raw syntax check. The body call is
the previous exact exchange program, and the other source tags are
dispatched to that same program without change. -/
def lambdaExchangeFront (X : Program 2) (V : Program 1) : Program 2 :=
  branch (lambdaExchangeAt (header 2 2) 0) X (lambdaExchangeActive X V)

def LiteralLambdaExchangeEquation : Prop :=
  ∀ (hp : HeadPairs) (dom child dom' child' : Nat),
    let left := packNode 2 [dom,child]
    let right := packNode 2 [dom',child']
    (bits hp left right).1 = ((syntaxBits left).1 && (syntaxBits right).1 &&
      (dom == dom') && (bits hp child child').1)

def LiteralLambdaExchangeReject : Prop :=
  ∀ (hp : HeadPairs) (dom child raw : Nat),
    (∀ fields, unpackNode raw = some (2,fields) → fields.length ≠ 2) →
    (bits hp (packNode 2 [dom,child]) raw).1 = false

def LambdaExchangeFrontCalibrated : Prop :=
  ∀ (s : Settings) (X : Program 2) (V : Program 1), ActualTermExchange s X → ActualRawSyntax V →
    ActualTermExchange s (lambdaExchangeFront X V)

def OpenLiteralLambdaExchange : Prop :=
  ∀ (X : Program 2) (V : Program 1) (B : Positive (Fin 1))
    (α : Type) (Γ : List (Formula α)) (dom child dom' child' : OTerm α),
    let q := lambdaTerm dom child
    let r := lambdaTerm dom' child'
    D B Γ (programGraph (lambdaExchangeFront X V) (suc z) ![q,r]) ↔
      (D B Γ (unary V (suc z) q) ∧ D B Γ (unary V (suc z) r) ∧
        D B Γ (eqn dom dom') ∧ D B Γ (programGraph X (suc z) ![child,child']))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLambdaExchangeTargetsV1
