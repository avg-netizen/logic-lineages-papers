module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaAuxMatrixTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionLambdaProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedApplicationProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedGrammarLambdaOwnTermPartProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseApplicationOutputCoreReportSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaAuxMatrixProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalControlGraphSupportProof (valueUnique)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSupportProof (cancelSuc)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc sucRelabel)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalCoverSelectedGrammarLambdaOwnTermPartProof (lambdaRename)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseApplicationOutputCoreReportSyntaxProof (auxiliaryRename)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1
  (exact_MatrixColumnReports matrixColumnReportRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionLambdaProofV1 (exact_MatrixProjectedLambda)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedApplicationProofV1 (exact_MatrixProjectedApplication)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1 (singletonMatrixValue)
open Paper16AccessibilityMilestoneSharedExchangeBetaAuxMatrixTargetsV1

attribute [local irreducible] programGraph

set_option maxHeartbeats 210000 in
theorem exact_OpenBetaAuxMatrixCoordinates : OpenBetaAuxMatrixCoordinates := by
  intro M B α Γ outside depth dom cod body inner left goal actual use
  refine exact_MatrixColumnReports true M B α Γ outside (suc depth) body goal ?_
  intro β j Δ newBody keep atBody
  refine exact_MatrixColumnReports true M B β Δ (outside.relabel j) (depth.relabel j) (inner.relabel j)
    (goal.relabel j) ?_
  intro γ k Θ newInner stay atInner
  let ren := k ∘ j
  have scope (φ : Formula α) (mem : φ ∈ Γ) : φ.relabel ren ∈ Θ := by
    simpa only [ren,formulaRelabelComposition] using stay _ (keep φ mem)
  let a := outside.relabel ren
  let d := depth.relabel ren
  let t := dom.relabel ren
  let u := cod.relabel ren
  let b := body.relabel ren
  let v := inner.relabel ren
  let b' := newBody.relabel k
  let q := auxiliaryTerm t u (lambdaTerm t b) v
  let q' := auxiliaryTerm t u (lambdaTerm t b') newInner
  have movedB : D B Θ (matrixColumnReport true M a (suc d) b b') := by
    simpa only [matrixColumnReportRename,sucRelabel,a,d,b,b',ren,Term.relabel_relabel]
      using renameInto atBody k Θ stay
  have movedV : D B Θ (matrixColumnReport true M a d v newInner) := by
    simpa only [a,d,v,ren,Term.relabel_relabel] using atInner
  have previous : D B Θ (matrixColumnReport true M a d q (left.relabel ren)) := by
    simpa only [matrixColumnReportRename,auxiliaryRename,lambdaRename,q,a,d,t,u,b,v]
      using renameInto actual ren Θ scope
  have correct : D B Θ (matrixColumnReport true M a d q q') :=
    exact_MatrixProjectedApplication M B γ Θ a d t u (lambdaTerm t b) v (lambdaTerm t b') newInner
      (exact_MatrixProjectedLambda M a d t b b' movedB) movedV
  have eq : D B Θ (eqn (left.relabel ren) q') :=
    (valueUnique (singletonMatrixValue M) (suc (left.relabel ren)) (suc q') ![a,d,q] previous correct).map cancelSuc
  rw [formulaRelabelComposition]
  exact use γ ren Θ b' newInner scope movedB movedV eq

#print axioms exact_OpenBetaAuxMatrixCoordinates

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaAuxMatrixProofV1
