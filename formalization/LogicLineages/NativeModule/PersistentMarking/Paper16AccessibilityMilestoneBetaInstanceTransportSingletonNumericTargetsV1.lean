module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserTableEvaluationProof

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonNumericTargetsV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptance (constantZero)
open NumberedWindowPairAlgorithm (pair)
open NumberedWindowFieldAlgorithm (unpackNode packNode)
open NumberedWindowInternalSparsePathEnvelope (run field)
open NumberedWindowInternalSparseFieldCell (cellHead cellTail)
open NumberedWindowInternalSparseFieldParser (scratchTable)
open NumberedWindowInternalLiteralTypedContextMemoProof (selectedContextMemo)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1

def matrixRowValue (bound : Program 3) (input depth raw : Nat) : Nat :=
  evaluate (selectedContextMemo (singletonMatrixStage bound)) (input ::ᵥ depth ::ᵥ raw ::ᵥ nil)

def matrixTermValue (bound : Program 3) (input depth raw : Nat) : Nat :=
  run cellHead (matrixRowValue bound input depth raw)

def matrixArgsValue (bound : Program 3) (input depth raw : Nat) : Nat :=
  run cellTail (matrixRowValue bound input depth raw)

def matrixTableValue (bound : Program 3) (input prior : Nat) : Nat :=
  evaluate (scratchTable (constantZero 2) (singletonMatrixStage bound)) (prior ::ᵥ input ::ᵥ 0 ::ᵥ nil)

def matrixTapeValue (bound : Program 3) (input prior : Nat) : List.Vector Nat 4 :=
  prior ::ᵥ matrixTableValue bound input prior ::ᵥ input ::ᵥ 0 ::ᵥ nil

def MatrixNumericKeys : Prop :=
  ∀ (bound : Program 3) (input depth raw prior : Nat),
    pair depth raw = prior + 1 →
    let tape := matrixTapeValue bound input prior
    evaluate matrixDepth tape = depth ∧ evaluate matrixRaw tape = raw

def MatrixNumericLookup : Prop :=
  ∀ (bound : Program 3) (dp qp : Program 4) (input prior depth raw : Nat),
    let tape := matrixTapeValue bound input prior
    evaluate dp tape = depth → evaluate qp tape = raw → pair depth raw ≤ prior →
    evaluate (matrixChildRow dp qp) tape = matrixRowValue bound input depth raw

def MatrixNumericParts : Prop :=
  ∀ (bound : Program 3) (input depth raw prior : Nat),
    pair depth raw = prior + 1 →
    let tape := matrixTapeValue bound input prior
    matrixTermValue bound input depth raw = evaluate (matrixRoute (matrixTermCases bound)) tape ∧
    matrixArgsValue bound input depth raw = evaluate matrixArgs tape

def MatrixNumericField : Prop :=
  ∀ (raw tag i : Nat) (fields : List Nat), unpackNode raw = some (tag,fields) →
    i < fields.length → run (field i) raw = fields.getD i 0

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonNumericTargetsV1
