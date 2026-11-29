module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftReportTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftReportProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceBranchProof (successorBranchIntro successorBranchElim)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalLessThanSupportProof (zeroConstantValue)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z unary)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseRawFunctionFrame (onRaw)
open NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof (onTape)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftReportTargetsV1

attribute [local irreducible] programGraph

theorem exact_OpenMatrixShiftReport : OpenMatrixShiftReport := by
  intro V B α Γ raw amount cutoff out typed
  let binary : Fin 2 → OTerm α := ![raw,amount]
  let endpoint : Fin 3 → OTerm α := ![amount,z,raw]
  let extract : Fin 3 → Program 2 := ![.projection 1,constantZero 2,.projection 0]
  have guarded (c : OTerm α) :
      D B Γ (programGraph (matrixShift V) out ![amount,c,raw]) ↔
        D B Γ (programGraph matrixShiftValue out ![amount,c,raw]) := by
    let xs : Fin 3 → OTerm α := ![amount,c,raw]
    have yes : D B Γ (programGraph (onRaw V 2) (suc z) xs) := onTape V 2 (suc z) xs typed
    exact ⟨successorBranchElim (onRaw V 2) (constantOne 3) matrixShiftValue out z xs yes,
      successorBranchIntro (onRaw V 2) (constantOne 3) matrixShiftValue out z xs yes⟩
  have read : ∀ i, D B Γ (programGraph (extract i) (endpoint i) binary) :=
    fun i => Fin.cases (projectionValue 1 binary) (Fin.cases (zeroConstantValue binary)
      (Fin.cases (projectionValue 0 binary) (fun h => Fin.elim0 h))) i
  refine ⟨guarded cutoff,?_⟩
  constructor
  · intro found
    exact (guarded z).mp (compositionRecover (matrixShift V) extract out binary endpoint found read)
  · intro found
    exact compositionValue (matrixShift V) extract out binary endpoint ((guarded z).mpr found) read

#print axioms exact_OpenMatrixShiftReport

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftReportProofV1
