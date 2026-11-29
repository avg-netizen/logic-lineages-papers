module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeMatrixScratchEntryTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestPredecessorProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeMatrixScratchEntryProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalControlGraphSupportProof (programRename compositionValue valueUnique outputTransport)
open ID1Completion.InternalEqualityTest (predecessor)
open ID1Completion.InternalEqualityTestPredecessorProof (predecessorSuccessor)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSupportProof (congSuc)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1
  (matrixColumnReportRename exact_MatrixColumnReports)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixScratchParserTargetsV2 (matrixScratchEntry)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1 (singletonMatrixValue)
open Paper16AccessibilityMilestoneSharedExchangeMatrixScratchEntryTargetsV1

attribute [local irreducible] programGraph singletonMatrixValue

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem fromColumn (M : Program 3) (arg depth raw out : OTerm α)
    (checked : D B Γ (matrixColumnReport true M arg depth raw out)) :
    D B Γ (programGraph (matrixScratchEntry M) out ![arg,depth,raw]) := by
  let P := singletonMatrixValue M
  apply compositionValue predecessor (fun _ : Fin 1 => P) out ![arg,depth,raw] ![suc out] (predecessorSuccessor out)
  intro i
  obtain rfl := Fin.eq_zero i
  exact checked

theorem exact_MatrixScratchEntryExactly : MatrixScratchEntryExactly := by
  intro M B α Γ arg depth raw out
  constructor
  · intro entry
    let goal := matrixColumnReport true M arg depth raw out
    apply exact_MatrixColumnReports true M B α Γ arg depth raw goal
    intro β j Δ chosen keep live
    let a := arg.relabel j
    let d := depth.relabel j
    let q := raw.relabel j
    let o := out.relabel j
    have observed : D B Δ (programGraph (matrixScratchEntry M) o ![a,d,q]) := by
      simpa only [programRename,tripleInputsRename,a,d,q,o] using renameInto entry j Δ keep
    have compared := fromColumn M a d q chosen live
    have same := valueUnique (matrixScratchEntry M) chosen o ![a,d,q] compared observed
    simp only [goal,matrixColumnReportRename]
    exact outputTransport (singletonMatrixValue M) (suc chosen) (suc o) ![a,d,q] (same.map congSuc) live
  · exact fromColumn M arg depth raw out

#print axioms exact_MatrixScratchEntryExactly

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeMatrixScratchEntryProofV1
