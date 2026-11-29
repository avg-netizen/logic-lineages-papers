module

public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonGuardedCalibrationProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypedContextMemoProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeMemoStepTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeEmitterDefinitions
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionDefinitions

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion
open InternalAcceptance (branch constantZero)
open InternalEqualityTest (subtract predecessor)
open InternalRawListRecursion (lookup)
open NumberedWindowInternalSparsePair (pair)
open NumberedWindowInternalSparseFieldCell (cellHead cellTail cellGood)
open NumberedWindowInternalSparsePathEnvelope (field nodeGood)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalAuxExchangeMemoStepTargets
  (currentKey rawSource rawTarget unaryAfter binaryAfter)
open NumberedWindowInternalLiteralTypedContextMemoProof (selectedContextMemo)
open NumberedWindowInternalLiteralSingletonAtomsNumericProof (singletonSyntax)
open NumberedWindowInternalLiteralSingletonDepthNumericProof (DepthInstanceFit)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundInstance ShiftHitFit)
open NumberedWindowInternalSparseTypedRawTargets (ActualRawSyntax)

/-- Each stage reads [prior index, prior table, inserted argument, zero].
The pair at the next index stores the actual binder depth and raw code. -/
abbrev matrixDepth : Program 4 := rawSource
abbrev matrixRaw : Program 4 := rawTarget

def matrixField (i : Nat) : Program 4 := unaryAfter (field i) matrixRaw

def matrixChildKey (d q : Program 4) : Program 4 := binaryAfter pair d q

def matrixChildOffset (key : Program 4) : Program 4 :=
  binaryAfter subtract key (.projection 0)

def matrixChildRow (d q : Program 4) : Program 4 :=
  binaryAfter lookup (matrixChildOffset (matrixChildKey d q)) (.projection 1)

def matrixChildTerm (d q : Program 4) : Program 4 := unaryAfter cellHead (matrixChildRow d q)
def matrixChildArgs (d q : Program 4) : Program 4 := unaryAfter cellTail (matrixChildRow d q)

def matrixNode (tag : Nat) (fields : List (Program 4)) : Program 4 :=
  consOf (literal 4 tag) (fields.foldr consOf (constantZero 4))

def matrixTermProbe (tag arity : Nat) : Program 4 :=
  unaryAfter (nodeGood (literal 1 tag) arity) matrixRaw

/-- The bound callback returns a successor-packed term on [argument,
depth, raw bound]. All other term constructors are explicit stages. -/
def matrixBound (bound : Program 3) : Program 4 :=
  unaryAfter predecessor (.composition bound ![.projection 2,matrixDepth,matrixRaw])

def matrixLambda : Program 4 :=
  matrixNode 2 [matrixField 0,matrixChildTerm (unaryAfter .succ matrixDepth) (matrixField 1)]

def matrixOrdinary : Program 4 :=
  matrixNode 4 [matrixField 0,matrixChildArgs matrixDepth (matrixField 1)]

def matrixNumbered : Program 4 :=
  matrixNode 5 [matrixField 0,matrixField 1,matrixField 2,
    matrixChildArgs matrixDepth (matrixField 3),matrixChildArgs matrixDepth (matrixField 4)]

def matrixAuxiliary : Program 4 :=
  matrixNode 6 [matrixField 0,matrixField 1,matrixChildTerm matrixDepth (matrixField 2),
    matrixChildTerm matrixDepth (matrixField 3)]

def matrixTermCases (bound : Program 3) : List (Nat × Nat × Program 4) :=
  [(0,2,matrixRaw),(1,2,matrixBound bound),(2,2,matrixLambda),(3,1,matrixRaw),
   (4,2,matrixOrdinary),(5,5,matrixNumbered),(6,4,matrixAuxiliary)]

def matrixRoute : List (Nat × Nat × Program 4) → Program 4
  | [] => constantZero 4
  | (tag,arity,atTag)::rest => branch (matrixTermProbe tag arity) (matrixRoute rest) atTag

def matrixArgs : Program 4 :=
  branch (unaryAfter cellGood matrixRaw) (constantZero 4)
    (consOf (matrixChildTerm matrixDepth (unaryAfter cellHead matrixRaw))
      (matrixChildArgs matrixDepth (unaryAfter cellTail matrixRaw)))

/-- Both actual output codes live in a single raw cell. The terms and
argument lists use one earlier table, including below lambda where the
depth coordinate is incremented. -/
def singletonMatrixStage (bound : Program 3) : Program 4 :=
  consOf (matrixRoute (matrixTermCases bound)) matrixArgs

def singletonMatrixValue (bound : Program 3) : Program 3 :=
  .composition .succ (fun _ : Fin 1 =>
    .composition cellHead (fun _ : Fin 1 => selectedContextMemo (singletonMatrixStage bound)))

def singletonMatrixSeed (V : Program 1) (H : Program 2) : Program 3 :=
  branch (singletonSyntax V) (constantZero 3) (singletonMatrixValue (boundInstance H))

def ConcreteSingletonMatrixFit : Prop :=
  ∀ (V : Program 1) (H : Program 2), ActualRawSyntax V → ShiftHitFit H →
    DepthInstanceFit (singletonMatrixSeed V H)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1
