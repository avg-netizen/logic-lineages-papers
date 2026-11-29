module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsMatrixPhysicalTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsMatrixPhysicalFinishProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsMatrixPhysicalScopeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsRelativeQueriesProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsMatrixPhysicalProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundInstance)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyTargetsV1
  (lexicalInstanceShift lexicalInstanceSyntax)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1 (matrixColumnReportRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEmptyArgsTargetsV1 (matrixArgumentValue)
open Paper16AccessibilityMilestoneSharedExchangeFAbsImageColumnsTargetsV1
open Paper16AccessibilityMilestoneSharedExchangeFAbsMatrixPhysicalTargetsV1
open Paper16AccessibilityMilestoneSharedExchangeFAbsMatrixPhysicalScopeProofV1 (fAbsPhysicalImageRename)
open Paper16AccessibilityMilestoneSharedExchangeFAbsMatrixPhysicalFinishProofV1 (exact_OpenFAbsMatrixPhysicalFinish)
open Paper16AccessibilityMilestoneSharedExchangeFAbsRelativeQueriesProofV1 (exact_OpenFAbsRelativeQueries)

attribute [local irreducible] programGraph lexicalInstanceShift lexicalInstanceSyntax boundInstance

set_option maxHeartbeats 320000 in
theorem exact_OpenFAbsMatrixPhysicalReplay : OpenFAbsMatrixPhysicalReplay := by
  intro F Decl TV HV B α Γ arg depth f dom cod label bs es lb le whole old parsed joined singleton
    q r left right goal H M typed physical src dst use
  let xs : Fin 5 → Fin 3 → OTerm α :=
    ![![arg,depth,bs],![arg,depth,es],![arg,suc depth,lb],![arg,suc depth,le],![arg,suc depth,whole] ]
  refine exact_OpenFAbsRelativeQueries 3 5 (fun _ => matrixArgumentValue M) B α Γ xs goal ?_
  intro β j Δ ys keep held
  let a := arg.relabel j
  let d := depth.relabel j
  have typedAt : D B Δ (unary (lexicalInstanceSyntax F Decl TV HV) (suc z) a) := by
    simpa only [unaryRename,sucRelabel,zRelabel] using renameInto typed j Δ keep
  have atLeft : D B Δ (matrixColumnReport true M a d (q.relabel j) (left.relabel j)) := by
    simpa only [matrixColumnReportRename] using renameInto src j Δ keep
  have atRight : D B Δ (matrixColumnReport true M a d (r.relabel j) (right.relabel j)) := by
    simpa only [matrixColumnReportRename] using renameInto dst j Δ keep
  have frame := fAbsPhysicalImageRename f dom cod label bs es lb le whole old parsed joined singleton q r j Δ keep physical
  have cols : FAbsImageColumns M B Δ a d (bs.relabel j) (es.relabel j) (lb.relabel j) (le.relabel j)
      (whole.relabel j) (ys 0) (ys 1) (ys 2) (ys 3) (ys 4) := by
    constructor
    · change D B Δ (programGraph (matrixArgumentValue M) (ys 0) ![a,d,bs.relabel j])
      have read := held 0
      change D B Δ (programGraph (matrixArgumentValue M) (ys 0)
        (fun n => ((![arg,depth,bs] : Fin 3 → OTerm α) n).relabel j)) at read
      simpa only [tripleInputsRename] using read
    · change D B Δ (programGraph (matrixArgumentValue M) (ys 1) ![a,d,es.relabel j])
      have read := held 1
      change D B Δ (programGraph (matrixArgumentValue M) (ys 1)
        (fun n => ((![arg,depth,es] : Fin 3 → OTerm α) n).relabel j)) at read
      simpa only [tripleInputsRename] using read
    · change D B Δ (programGraph (matrixArgumentValue M) (ys 2) ![a,suc d,lb.relabel j])
      have read := held 2
      change D B Δ (programGraph (matrixArgumentValue M) (ys 2) (fun n => ((![arg,suc depth,lb] : Fin 3 → OTerm α) n).relabel j)) at read
      simpa only [tripleInputsRename,sucRelabel] using read
    · change D B Δ (programGraph (matrixArgumentValue M) (ys 3) ![a,suc d,le.relabel j])
      have read := held 3
      change D B Δ (programGraph (matrixArgumentValue M) (ys 3) (fun n => ((![arg,suc depth,le] : Fin 3 → OTerm α) n).relabel j)) at read
      simpa only [tripleInputsRename,sucRelabel] using read
    · change D B Δ (programGraph (matrixArgumentValue M) (ys 4) ![a,suc d,whole.relabel j])
      have read := held 4
      change D B Δ (programGraph (matrixArgumentValue M) (ys 4) (fun n => ((![arg,suc depth,whole] : Fin 3 → OTerm α) n).relabel j)) at read
      simpa only [tripleInputsRename,sucRelabel] using read
  refine exact_OpenFAbsMatrixPhysicalFinish F Decl TV HV B β Δ a d (f.relabel j) (dom.relabel j)
    (cod.relabel j) (label.relabel j) (bs.relabel j) (es.relabel j) (lb.relabel j) (le.relabel j)
    (whole.relabel j) (old.relabel j) (parsed.relabel j) (joined.relabel j) (singleton.relabel j)
    (q.relabel j) (r.relabel j) (left.relabel j) (right.relabel j) (ys 0) (ys 1) (ys 2) (ys 3) (ys 4)
    (goal.relabel j) typedAt frame atLeft atRight cols ?_
  intro γ k Θ bs' es' b' e' w' old' parsed' joined' stay output
  let ren := k ∘ j
  have scope (φ : Formula α) (mem : φ ∈ Γ) : φ.relabel ren ∈ Θ := by
    simpa only [ren,formulaRelabelComposition] using stay _ (keep φ mem)
  rw [formulaRelabelComposition]
  exact use γ ren Θ bs' es' b' e' w' old' parsed' joined' scope
    (by simpa only [ren,Term.relabel_relabel] using output)

#print axioms exact_OpenFAbsMatrixPhysicalReplay

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsMatrixPhysicalProofV1
