module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2
public import LogicLineages.PersistentMarking.NumberedWindowInternalFunctionalRawRepackDefinitions
public import LogicLineages.PersistentMarking.NumberedWindowInternalScratchAppendOpenTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralRootDispatchNumericProof

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsLiteralTargetsV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program evaluate)
open LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion
open InternalAcceptance (branch conjunction constantZero)
open InternalEqualityTest (equalityTest)
open InternalApplicationValidityStackAppend (append)
open InternalListCodec (consCode)
open List.Vector
open NumberedWindowFieldAlgorithm (packNode)
open NumberedWindowInternalFreshProbeDispatchProgram (literal afterPredecessor)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalFunctionalRawRepack (repack)
open NumberedWindowInternalLiteralRootDispatchNumericProof (LeafFit)
open NumberedWindowInternalLiteralTypedContextMemoProof (selectedContextMemo)
open NumberedWindowInternalSparseFieldCell (cellGood cellHead cellTail)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalSparsePathEnvelope (nodeGood)
open NumberedWindowInternalSparseRawFunctionFrame (onRaw frameSlot)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1 (singletonMatrixStage)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftBound)
open NumberedWindowRootDispatchAlgorithm (fixed)

def shiftArgsOne : Program 1 :=
  .composition cellTail (fun _ : Fin 1 => .composition
    (selectedContextMemo (singletonMatrixStage matrixShiftBound)) ![literal 1 1,constantZero 1,.projection 0])

def fAbsDomain : Program 3 := .composition cellHead ![frameSlot 1 0]
def fAbsCodomain : Program 3 := .composition cellTail ![frameSlot 1 0]
def fAbsLabel : Program 3 := afterPredecessor (frameSlot 2 0)
def fAbsBase : Program 3 := .composition shiftArgsOne ![frameSlot 3 0]
def fAbsShiftedExtras : Program 3 := .composition shiftArgsOne ![frameSlot 4 0]
def fAbsParsedExtras : Program 3 := .composition parser ![fAbsShiftedExtras]

def fAbsFresh : Program 3 :=
  consOf (literal 3 1) (consOf fAbsDomain (consOf (constantZero 3) (constantZero 3)))

def fAbsAppendedScratch : Program 3 := .composition append
  ![afterPredecessor fAbsParsedExtras,.composition consCode ![fAbsFresh,constantZero 3] ]

def fAbsExtras : Program 3 := .composition repack ![fAbsAppendedScratch]

def fAbsBody : Program 3 :=
  consOf (literal 3 5) (consOf (frameSlot 0 0) (consOf fAbsCodomain (consOf fAbsLabel
    (consOf fAbsBase (consOf fAbsExtras (constantZero 3))))))

def fAbsTarget : Program 3 :=
  consOf (literal 3 2) (consOf fAbsDomain (consOf fAbsBody (constantZero 3)))

def nonzeroBit (p : Program 3) : Program 3 := branch p (constantZero 3) (literal 3 1)

def fAbsLiteral : Program 3 :=
  conjunction (onRaw (nodeGood (literal 1 5) 5) 0)
    (conjunction (.composition cellGood ![frameSlot 1 0])
      (conjunction (nonzeroBit (frameSlot 2 0))
        (conjunction (nonzeroBit fAbsParsedExtras)
          (.composition equalityTest ![fAbsTarget,.projection 2]))))

/-- The actual original root leaf is retained. On tag 5 a successor
selection also proves the literal shifted lambda body at its exact raw
target and on the same source tape. -/
def fAbsFrontLeaf (leaves : Nat → Program 3) (t : Nat) : Program 3 :=
  if t = 5 then conjunction (leaves t) fAbsLiteral else leaves t

def FAbsFrontLeafFit : Prop :=
  ∀ entries heads leaves, LeafFit (fixed entries heads) leaves →
    LeafFit (fixed entries heads) (fAbsFrontLeaf leaves)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsLiteralTargetsV1
