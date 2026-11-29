module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeLambdaTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAuxProfileObserversProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralBetaLeafProof

/-! The three original atomic-lambda observer shapes, independent of the
arithmetic-scalar calibration of the retired edge front. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeLambdaAtomTargetsV2

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptance (branch conjunction constantZero)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalLiteralAuxProfileObserversProof (unaryObserver)
open NumberedWindowInternalLiteralBetaLeafProof (rawLambdaShape)
open NumberedWindowInternalLiteralBiAuxBaseWindowLiftProof (joinedBiAuxBase)
open NumberedWindowInternalLiteralRoundObserverTargets (Preserves)
open NumberedWindowInternalLiteralTypedMemoUnfoldingProof (recursiveTypedMemo)
open NumberedWindowInternalSparsePathEnvelope (nodeGood applyUnary field)
open NumberedWindowScalarAlgorithm (Settings)
open Paper16AccessibilityMilestoneStructuralStackExchangeInductionTargetsV1 (ExchangeImagePrograms)
open Paper16AccessibilityMilestoneStructuralStackExchangeObservedAttachTargetsV1 (structuralExchangeProgram)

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

def lambdaAtomStamp (atom : AtomicBody) : Program 1 :=
  branch (lambdaAtomShape atom) (constantZero 1) .succ

def lambdaAtomObserver (atom : AtomicBody) : Program 3 := unaryObserver (lambdaAtomStamp atom)

def StructuralMemoPreservesLambdaAtom : Prop :=
  ∀ (s : Settings) (atom : AtomicBody) (P : ExchangeImagePrograms) (base : Program 2) (T V TV baseM : Program 1),
    let X := structuralExchangeProgram P
    let Base := joinedBiAuxBase s X base T V TV baseM
    Preserves (recursiveTypedMemo Base) (lambdaAtomObserver atom)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeLambdaAtomTargetsV2
