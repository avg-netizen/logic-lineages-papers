module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleMatrixQueryFamilyTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalFiniteBlocksSubstitutionProof
public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleMatrixQueryFamilyProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalFiniteBlocksSubstitutionProof (renameIdentity)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1
  (exact_MatrixColumnReports matrixColumnReportRename)
open Paper16AccessibilityMilestoneCommonTupleMatrixQueryFamilyTargetsV1

theorem exact_OpenMatrixQueryFamily : OpenMatrixQueryFamily := by
  intro n
  induction n with
  | zero =>
    intro kind M B α Γ input depth source goal use
    have keep (p : Formula α) (mem : p ∈ Γ) : p.relabel id ∈ Γ := by
      simpa only [renameIdentity] using mem
    have result := use α id Γ Fin.elim0 keep (fun i => Fin.elim0 i)
    simpa only [renameIdentity] using result
  | succ n ih =>
    intro kind M B α Γ input depth source goal use
    apply exact_MatrixColumnReports (kind 0) M B α Γ input depth (source 0) goal
    intro β j Δ first keep firstCall
    apply ih (fun i => kind i.succ) M B β Δ (input.relabel j) (depth.relabel j)
      (fun i => (source i.succ).relabel j) (goal.relabel j)
    intro γ k Ω rest stay calls
    let m := k ∘ j
    let outputs : Fin (n+1) → OTerm γ := Fin.cons (first.relabel k) rest
    have retained (p : Formula α) (mem : p ∈ Γ) : p.relabel m ∈ Ω := by
      simpa only [m,formulaRelabelComposition] using stay _ (keep p mem)
    have reports (i : Fin (n+1)) : D B Ω (matrixColumnReport (kind i) M
        (input.relabel m) (depth.relabel m) ((source i).relabel m) (outputs i)) := by
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa only [matrixColumnReportRename,Term.relabel_relabel,m,outputs,Fin.cons_zero]
          using renameInto firstCall k Ω stay
      · simpa only [Term.relabel_relabel,m,outputs,Fin.cons_succ] using calls i
    have result := use γ m Ω outputs retained reports
    simpa only [m,formulaRelabelComposition] using result
#print axioms exact_OpenMatrixQueryFamily
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleMatrixQueryFamilyProofV1
