module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixTermReportTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixTermReportProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalControlGraphSupportProof (compositionValue programRename successorValue)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (inputsRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparseFieldCell (cellHead)
open NumberedWindowInternalLiteralTypedContextMemoProof (selectedContextMemo)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixTermReportTargetsV1

attribute [local irreducible] programGraph

private theorem packHead {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
    (bound : Program 3) (input depth raw row value : OTerm α)
    (existsRow : D B Γ (programGraph (selectedContextMemo (singletonMatrixStage bound)) row ![input,depth,raw]))
    (head : D B Γ (unary cellHead value row)) :
    D B Γ (programGraph (singletonMatrixValue bound) (suc value) ![input,depth,raw]) := by
  let S := selectedContextMemo (singletonMatrixStage bound)
  let C : Program 3 := .composition cellHead (fun _ : Fin 1 => S)
  let tape : Fin 3 → OTerm α := ![input,depth,raw]
  have read : D B Γ (programGraph C value tape) := by
    apply compositionValue cellHead (fun _ : Fin 1 => S) value tape ![row] head
    intro i
    obtain rfl := Fin.eq_zero i
    exact existsRow
  apply compositionValue .succ (fun _ : Fin 1 => C) (suc value) tape ![value] (successorValue ![value])
  intro i
  obtain rfl := Fin.eq_zero i
  exact read

theorem exact_MatrixTermReportCases : MatrixTermReportCases := by
  intro bound B α Γ input depth raw goal use
  let R := selectedContextMemo (singletonMatrixStage bound)
  apply programCases R ![input,depth,raw] goal
  intro β j Δ row keep selected
  simp only [tripleInputsRename] at selected
  apply programCases cellHead ![row] (goal.relabel j)
  intro γ k Θ term stay head
  simp only [inputsRename] at head
  have report := renameInto selected k Θ stay
  simp only [programRename,tripleInputsRename,Term.relabel_relabel] at report
  let n := k ∘ j
  have keep' : ∀ f ∈ Γ, f.relabel n ∈ Θ := by
    intro f mem
    simpa only [n,formulaRelabelComposition] using stay _ (keep f mem)
  rw [formulaRelabelComposition]
  exact use γ n Θ (row.relabel k) term keep' report head
    (packHead bound (input.relabel n) (depth.relabel n) (raw.relabel n) (row.relabel k) term report head)

#print axioms exact_MatrixTermReportCases

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixTermReportProofV1
