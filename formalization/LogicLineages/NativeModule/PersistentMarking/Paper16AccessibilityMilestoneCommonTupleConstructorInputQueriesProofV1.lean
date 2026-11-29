module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorInputQueriesTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleMatrixQueryFamilyProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextArgsParserProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorInputQueriesProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc sucRelabel zRelabel)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (parserRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open Paper16AccessibilityMilestoneCommonTupleMatrixQueryFamilyProofV1 (exact_OpenMatrixQueryFamily)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextArgsParserTargetsV1 (parserPresent)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextArgsParserProofV1 (exact_OpenGuardedArgsParserCases)
open Paper16AccessibilityMilestoneCommonTupleConstructorInputQueriesTargetsV1

attribute [local irreducible] ID1Completion.InternalControlGraph.programGraph

set_option maxHeartbeats 650000 in
theorem exact_OpenConstructorInputQueries : OpenConstructorInputQueries := by
  intro M B α Γ input depth a b left right goal leftParse rightParse use
  apply exact_OpenGuardedArgsParserCases B α Γ left goal leftParse
  intro β j Δ ls keep parsedLeft
  change D B Δ (parserGraph (suc ls) (left.relabel j)) at parsedLeft
  have rightHere := renameInto rightParse j Δ keep
  simp only [parserPresent,unaryRename,sucRelabel,zRelabel] at rightHere
  apply exact_OpenGuardedArgsParserCases B β Δ (right.relabel j) (goal.relabel j) rightHere
  intro γ k Ω rs stay parsedRight
  change D B Ω (parserGraph (suc rs) ((right.relabel j).relabel k)) at parsedRight
  let m := k ∘ j
  have retained (p : Formula α) (mem : p ∈ Γ) : p.relabel m ∈ Ω := by
    simpa only [m,formulaRelabelComposition] using stay _ (keep p mem)
  have leftHere := renameInto parsedLeft k Ω stay
  rw [parserRename,sucRelabel] at leftHere
  let sources : Fin 4 → OTerm γ :=
    ![a.relabel m,b.relabel m,left.relabel m,right.relabel m]
  apply exact_OpenMatrixQueryFamily 4 ![true,true,false,false] M B γ Ω
    (input.relabel m) (depth.relabel m) sources ((goal.relabel j).relabel k)
  intro δ l Ξ out onward reports
  let n := l ∘ m
  have all (p : Formula α) (mem : p ∈ Γ) : p.relabel n ∈ Ξ := by
    simpa only [n,formulaRelabelComposition] using onward _ (retained p mem)
  have parseL := renameInto leftHere l Ξ onward
  have parseR := renameInto parsedRight l Ξ onward
  simp only [parserRename,sucRelabel,Term.relabel_relabel] at parseL parseR
  have parserL : D B Ξ (parserGraph (suc ((ls.relabel k).relabel l)) (left.relabel n)) := by
    simpa only [n,m,Term.relabel_relabel,Function.comp_assoc] using parseL
  have parserR : D B Ξ (parserGraph (suc (rs.relabel l)) (right.relabel n)) := by
    simpa only [n,m,Term.relabel_relabel,Function.comp_assoc] using parseR
  have columns (i : Fin 4) : D B Ξ
      (Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1.matrixColumnReport
        ((![true,true,false,false] : Fin 4 → Bool) i) M (input.relabel n) (depth.relabel n)
        (((![a,b,left,right] : Fin 4 → OTerm α) i).relabel n) (out i)) := by
    have point : (sources i).relabel l =
        (((![a,b,left,right] : Fin 4 → OTerm α) i).relabel n) := by
      refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => Fin.cases ?_
        (fun noIndex => Fin.elim0 noIndex) i) i) i) i
      · change (a.relabel m).relabel l = a.relabel (l ∘ m)
        rw [Term.relabel_relabel]
      · change (b.relabel m).relabel l = b.relabel (l ∘ m)
        rw [Term.relabel_relabel]
      · change (left.relabel m).relabel l = left.relabel (l ∘ m)
        rw [Term.relabel_relabel]
      · change (right.relabel m).relabel l = right.relabel (l ∘ m)
        rw [Term.relabel_relabel]
    simpa only [point,Term.relabel_relabel,n] using reports i
  have result := use δ n Ξ ((ls.relabel k).relabel l) (rs.relabel l) out all parserL parserR columns
  simpa only [n,m,formulaRelabelComposition,Function.comp_assoc] using result
#print axioms exact_OpenConstructorInputQueries
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorInputQueriesProofV1
