module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBoundExchangeTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralBetaLeafProof
public import LogicLineages.PersistentMarking.NumberedWindowArithmeticScalarTargets

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLambdaAtomExchangeTargetsV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion
open InternalAcceptance (conjunction branch constantZero)
open InternalLessThan (constantOne)
open NumberedWindowInternalSparsePathEnvelope (nodeGood applyUnary field)
open NumberedWindowInternalLiteralBetaLeafProof (rawLambdaShape)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalSparseScalarEdgeTargets (ActualTermExchange)
open NumberedWindowArithmeticScalarTargets (fixed)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (seedInput)

inductive AtomicBody where
  | free
  | bound
  | bottom

def AtomicBody.tag : AtomicBody → Nat
  | .free => 0
  | .bound => 1
  | .bottom => 3

def AtomicBody.arity : AtomicBody → Nat
  | .bottom => 1
  | _ => 2

def lambdaAtomShape (atom : AtomicBody) : Program 1 :=
  conjunction rawLambdaShape (applyUnary (nodeGood (literal 1 atom.tag) atom.arity) (field 1))

def notLambdaAtomAt (atom : AtomicBody) (i : Fin 2) : Program 2 :=
  branch (seedInput (lambdaAtomShape atom) i) (constantOne 2) (constantZero 2)

/-- The original raw exchange has no row at a lambda whose sole body
is this atomic constructor. Record that rejection in its real AST
for both endpoints. -/
def lambdaAtomEdgeFront (atom : AtomicBody) (X : Program 2) : Program 2 :=
  conjunction X (conjunction (notLambdaAtomAt atom 0) (notLambdaAtomAt atom 1))

def LambdaAtomEdgeFrontCalibrated : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (atom : AtomicBody) (X : Program 2),
    ActualTermExchange (fixed S K) X →
    ActualTermExchange (fixed S K) (lambdaAtomEdgeFront atom X)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLambdaAtomExchangeTargetsV1
