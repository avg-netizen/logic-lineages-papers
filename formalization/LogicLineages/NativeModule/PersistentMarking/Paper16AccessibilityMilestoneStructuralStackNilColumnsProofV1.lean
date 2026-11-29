module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackNilColumnsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAnnotationNumericProofV1
import LogicLineages.PersistentMarking.NumberedWindowNumeralGraphChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserTableEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeCellEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairEvaluationProof

/-! The literal zero input does not run a recursive stage.
Frozen target SHA-256 `2b8328b18caf0fd35291c9d08a900e0b6a057973dce65dfe9c420ee3d5913aea`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackNilColumnsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram List.Vector
open NumberedWindowInternalSparseFieldParser (scratchRow)
open NumberedWindowInternalSparseFieldParserTableEvaluationProof (rowZero)
open NumberedWindowInternalSparseFieldCell (cellHead cellTail)
open NumberedWindowInternalSparsePairEvaluationProof (consValue)
open NumberedWindowInternalSparsePathEnvelope (run)
open NumberedWindowInternalSparsePathEnvelopeCellEvaluationProof (cellAt headTailOfCell)
open NumberedWindowNumeralGraphTargets (inputs)
open NumberedWindowNumeralGraphChecks (exact_NumeralGraph)
open NumberedWindowPairAlgorithm (pair)
open SourceComputabilityFormulaSupportProof (numeral)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1
open Paper16AccessibilityMilestoneStructuralStackAnnotationNumericProofV1 (applyValue)
open Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackNilColumnsTargetsV1

private theorem selectedBase (Base : Program 2) (R : Program 4) :
    run (.composition (scratchRow Base R) ![.projection 0,constantZero 1,constantZero 1]) 0 =
      evaluate Base (0 ::ᵥ 0 ::ᵥ nil) := by
  unfold run
  have tape : (List.Vector.ofFn (fun i : Fin 3 =>
    evaluate ((![.projection 0,constantZero 1,constantZero 1] : Fin 3 → Program 1) i)
      (0 ::ᵥ nil))) = 0 ::ᵥ 0 ::ᵥ 0 ::ᵥ nil := by
    apply List.Vector.ext
    intro i
    rw [List.Vector.get_ofFn]
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun k => Fin.elim0 k))) i
  rw [evaluate,tape,rowZero]

private theorem closedRow (p : Program 1) (out : Nat) (fit : run p 0 = out)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) :
    G B Γ p (numeral out) ![z] := by
  have proof := exact_NumeralGraph 1 p (0 ::ᵥ nil) B α Γ
  have xs : (inputs (0 ::ᵥ nil) : Fin 1 → ID1Completion.InternalGraphComposition.OTerm α) = ![z] := by
    funext i
    obtain rfl := Fin.eq_zero i
    rfl
  change evaluate p (0 ::ᵥ nil) = out at fit
  rw [xs,fit] at proof
  exact proof

theorem exact_OpenNilColumns : OpenNilColumns := by
  intro F D Ann Ty Head Arrow B α Γ
  have annRow : run (annotationRow F D) 0 = pair 0 0+1 := by
    unfold annotationRow
    rw [selectedBase]
    exact consValue 0 0
  have synRow : run (guardRow Ann Ty Head Arrow) 0 = pair 0 1+1 := by
    unfold guardRow
    rw [selectedBase]
    exact consValue 0 1
  obtain ⟨annT,annA⟩ := headTailOfCell (cellAt 0 0)
  obtain ⟨synT,synA⟩ := headTailOfCell (cellAt 0 1)
  exact ⟨closedRow (annType F D) 0 (by rw [annType,applyValue,annRow]; exact annT) B α Γ,
    closedRow (annArgs F D) 0 (by rw [annArgs,applyValue,annRow]; exact annA) B α Γ,
    closedRow (termGuard Ann Ty Head Arrow) 0 (by rw [termGuard,applyValue,synRow]; exact synT) B α Γ,
    closedRow (argsGuard Ann Ty Head Arrow) 1 (by rw [argsGuard,applyValue,synRow]; exact synA) B α Γ⟩

#print axioms exact_OpenNilColumns

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackNilColumnsProofV1
