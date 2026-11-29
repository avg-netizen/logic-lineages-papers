module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNumberedMeasureCombineTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverOrdinaryMeasureTargets

/-! A simultaneous physical table for the original term and argument
bounds, with transparent rows at every original constructor. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasureTargetsV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion
open InternalAcceptance (branch constantZero)
open InternalPairing (pairing)
open NumberedWindowCoverBoundsAlgorithm (bounds)
open NumberedWindowInternalAuxExchangeMemoStepTargets (currentKey unaryAfter binaryAfter)
open NumberedWindowInternalChosenAuxMeasureCombine (chosenCombine)
open NumberedWindowInternalCoverLambdaMeasureRowTargets (lambdaBump)
open NumberedWindowInternalCoverNumberedMeasureCombineTargets (numberedJoin)
open NumberedWindowInternalCoverOrdinaryMeasureTargets (ArgsMeasureCalibrated)
open NumberedWindowInternalFactoredCoverTargets (TermMeasureCalibrated)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalSparseFieldCell (cellGood cellHead cellTail)
open NumberedWindowInternalSparseFieldParser (scratchRow)
open NumberedWindowInternalSparsePair (fieldCons)
open NumberedWindowInternalSparsePathEnvelope (applyUnary field)
open NumberedWindowPairAlgorithm (pair)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1
  (rawConstructorRows typeAtChild listAtChild annotationBase)

def measureField (i : Nat) : Program 4 := unaryAfter (field i) currentKey

def namedMeasureRow : Program 4 := binaryAfter pairing (literal 4 1) (measureField 1)

def measureTermStage (fallback : Program 1) : Program 4 :=
  rawConstructorRows (unaryAfter fallback currentKey) ![
    namedMeasureRow,
    namedMeasureRow,
    unaryAfter lambdaBump (typeAtChild (measureField 1)),
    literal 4 (Encodable.encode ((1,0) : Nat × Nat)),
    unaryAfter lambdaBump (listAtChild (measureField 1)),
    .composition numberedJoin ![measureField 2,listAtChild (measureField 3),listAtChild (measureField 4)],
    binaryAfter chosenCombine (typeAtChild (measureField 2)) (typeAtChild (measureField 3))]

def measureArgsStage : Program 4 :=
  branch (unaryAfter cellGood currentKey) (constantZero 4)
    (binaryAfter chosenCombine (typeAtChild (unaryAfter cellHead currentKey))
      (listAtChild (unaryAfter cellTail currentKey)))

def measureStage (fallback : Program 1) : Program 4 :=
  binaryAfter fieldCons (measureTermStage fallback) measureArgsStage

def measureRow (fallback : Program 1) : Program 1 :=
  .composition (scratchRow annotationBase (measureStage fallback))
    ![.projection 0,constantZero 1,constantZero 1]

def actualTermMeasure (fallback : Program 1) : Program 1 :=
  applyUnary cellHead (measureRow fallback)

def actualArgsMeasure (fallback : Program 1) : Program 1 :=
  applyUnary cellTail (measureRow fallback)

def measureCode (raw : Nat) : Nat :=
  pair (Encodable.encode (bounds raw).1) (Encodable.encode (bounds raw).2) + 1

def ConstructorMeasureColumns : Prop :=
  ∀ fallback : Program 1, TermMeasureCalibrated fallback →
    TermMeasureCalibrated (actualTermMeasure fallback) ∧ ArgsMeasureCalibrated (actualArgsMeasure fallback)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasureTargetsV1
