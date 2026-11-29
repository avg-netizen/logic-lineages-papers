module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchMappedPermutationTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEmptyArgsTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSparseParsedCasesTargetsV1
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestDefinitions

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixScratchParserTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalApplicationCertificateConstructors (graph3)
open ID1Completion.InternalClosedPrograms (allBlock)
open ID1Completion.InternalStrongInduction (below)
open ID1Completion.InternalEqualityTest (predecessor)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapTargetsV1 (scratchMap)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1 (singletonMatrixValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEmptyArgsTargetsV1 (matrixArgumentValue)

def matrixScratchEntry (bound : Program 3) : Program 3 :=
  .composition predecessor (fun _ : Fin 1 => singletonMatrixValue bound)

def matrixScratchInputs {α : Type} (bound : Program 3)
    (raw input depth decoded rawMapped : OTerm α) : Formula α :=
  parserGraph (suc decoded) raw ⊓ graph3 (matrixArgumentValue bound) rawMapped input depth raw

def matrixScratchClause {α : Type} (bound : Program 3)
    (raw input depth decoded rawMapped scratchMapped : OTerm α) : Formula α :=
  (matrixScratchInputs bound raw input depth decoded rawMapped ⊓
    graph3 (scratchMap (matrixScratchEntry bound)) scratchMapped decoded input depth).imp
    (parserGraph (suc scratchMapped) rawMapped)

def matrixScratchMatrix {α : Type} (bound : Program 3) (raw : OTerm α) : Formula (α ⊕ Fin 5) :=
  let vars : Fin 5 → OTerm (α ⊕ Fin 5) := fun i => .var (.inr i)
  matrixScratchClause bound (raw.relabel Sum.inl) (vars 0) (vars 1) (vars 2) (vars 3) (vars 4)

def matrixScratchAtRaw {α : Type} (bound : Program 3) (raw : OTerm α) : Formula α :=
  allBlock (matrixScratchMatrix bound raw)

def matrixScratchPredicate {α : Type} (bound : Program 3) : Formula (α ⊕ Fin 1) :=
  matrixScratchAtRaw bound (.var (.inr 0))

def matrixScratchBelowRaw {α : Type} (bound : Program 3) (raw : OTerm α) : Formula α :=
  below (matrixScratchPredicate bound) raw

def MatrixScratchParserStep : Prop :=
  ∀ (bound : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (raw : OTerm α),
    D B Γ (matrixScratchBelowRaw bound raw) → D B Γ (matrixScratchAtRaw bound raw)

def MatrixScratchParserInduction : Prop :=
  ∀ (bound : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (raw : OTerm α),
    D B Γ (matrixScratchAtRaw bound raw)

/-- At real positive source parse and exact raw argument-column report,
the transformed sparse parse is exactly the actual original scratch map
of the source parser output, using the same matrix term callback. -/
def MatrixScratchParser : Prop :=
  ∀ (bound : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (raw input depth decoded rawMapped scratchMapped : OTerm α),
    D B Γ (matrixScratchInputs bound raw input depth decoded rawMapped) →
    (D B Γ (graph3 (scratchMap (matrixScratchEntry bound)) scratchMapped decoded input depth) ↔
      D B Γ (parserGraph (suc scratchMapped) rawMapped))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixScratchParserTargetsV1
