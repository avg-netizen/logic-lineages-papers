module

public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScalarEdgeTargets
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralRootDispatchOpenProof
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestDefinitions

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesExchangeTagTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldCell (cellHead)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseScalarEdgeTargets (ActualTermExchange)
open NumberedWindowScalarAlgorithm (Settings)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (seedInput)

def sameRawTag : Program 2 := .composition equalityTest ![seedInput cellHead 0,seedInput cellHead 1]

def taggedExchange (X : Program 2) : Program 2 := conjunction X sameRawTag

def RawTagObservation : Program 5 := .composition cellHead (fun _ => .projection 0)

def TaggedExchangeCalibration : Prop :=
  ∀ (s : Settings) (X : Program 2), ActualTermExchange s X → ActualTermExchange s (taggedExchange X)

/-- The directed primitive exchange reports the same constructor
category on the actual two raw endpoints. -/
def OpenTaggedExchange : Prop :=
  ∀ (X : Program 2) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (q r h : OTerm α),
    D B Γ (programGraph (taggedExchange X) (suc z) ![q,r]) →
    D B Γ (unary cellHead h q) →
    D B Γ (unary cellHead h r)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesExchangeTagTargetsV1
