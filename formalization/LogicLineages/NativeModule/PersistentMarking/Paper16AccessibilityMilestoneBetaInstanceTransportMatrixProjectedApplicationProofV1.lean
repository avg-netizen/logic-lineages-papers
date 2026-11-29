module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedApplicationTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixTermReportProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixApplicationProofV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseApplicationOutputCoreReportSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedApplicationProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalControlGraphSupportProof (programRename valueUnique outputTransport)
open ID1Completion.InternalTagArithmeticSyntaxProof (sucRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (cancelSuc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparseFieldCell (cellHead)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open NumberedWindowInternalSparseApplicationOutputCoreReportSyntaxProof (auxiliaryRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixTermReportProofV1 (exact_MatrixTermReportCases)
open Paper16AccessibilityMilestoneStructuralStackMatrixApplicationProofV2 (exact_MatrixApplicationRowIntro)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedApplicationTargetsV1

attribute [local irreducible] programGraph

private theorem knownHead {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
    (bound : Program 3) (input depth raw row computed observed : OTerm α)
    (first : D B Γ (unary cellHead computed row))
    (got : D B Γ (programGraph (singletonMatrixValue bound) (suc computed) ![input,depth,raw]))
    (want : D B Γ (programGraph (singletonMatrixValue bound) (suc observed) ![input,depth,raw])) :
    D B Γ (unary cellHead observed row) := by
  have equal := (valueUnique (singletonMatrixValue bound) (suc computed) (suc observed)
    ![input,depth,raw] got want).map cancelSuc
  exact outputTransport cellHead computed observed ![row] equal first

theorem exact_MatrixProjectedApplication : MatrixProjectedApplication := by
  intro bound B α Γ input depth dom cod fn arg fnResult argResult fnExpected argExpected
  let P := singletonMatrixValue bound
  let goal := programGraph P (suc (auxiliaryTerm dom cod fnResult argResult))
    ![input,depth,auxiliaryTerm dom cod fn arg]
  apply exact_MatrixTermReportCases bound B α Γ input depth fn goal
  intro β j Δ fRow fOut keep fRead fHead fActual
  let i := input.relabel j
  let d := depth.relabel j
  let f := fn.relabel j
  let a := arg.relabel j
  let fx := fnResult.relabel j
  let ax := argResult.relabel j
  have wantedF := renameInto fnExpected j Δ keep
  have wantedA := renameInto argExpected j Δ keep
  simp only [programRename,tripleInputsRename,sucRelabel] at wantedF wantedA
  have physicalF := knownHead bound i d f fRow fOut fx fHead fActual wantedF
  apply exact_MatrixTermReportCases bound B β Δ i d a (goal.relabel j)
  intro γ k Θ aRow aOut stay aRead aHead aActual
  have wanted := renameInto wantedA k Θ stay
  simp only [programRename,tripleInputsRename,sucRelabel] at wanted
  have physicalA := knownHead bound (i.relabel k) (d.relabel k) (a.relabel k) aRow aOut
    (ax.relabel k) aHead aActual wanted
  have fromF := renameInto fRead k Θ stay
  simp only [programRename,tripleInputsRename] at fromF
  have first := renameInto physicalF k Θ stay
  simp only [unaryRename] at first
  have made := exact_MatrixApplicationRowIntro bound B γ Θ (i.relabel k) (d.relabel k)
    ((dom.relabel j).relabel k) ((cod.relabel j).relabel k) (f.relabel k) (a.relabel k)
    (fx.relabel k) (ax.relabel k) (fRow.relabel k) aRow fromF first aRead physicalA
  simpa only [goal,programRename,tripleInputsRename,sucRelabel,auxiliaryRename] using made

#print axioms exact_MatrixProjectedApplication

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedApplicationProofV1
