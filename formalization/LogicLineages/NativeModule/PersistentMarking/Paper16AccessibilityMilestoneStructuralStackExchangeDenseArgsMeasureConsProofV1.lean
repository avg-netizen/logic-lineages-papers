module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureMergeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasureRowsProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalScratchQueryCasesProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.SourceComputabilityCompletion.Continuation20261116.OriginalExchangeBoundsPreservation.FoldValueProof

/-! Recover both actual cons measurements from one pair of child outputs. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureConsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalApplicationCertificateConstructorsSupportProof (unaryValue unaryRecover binaryRecover)
open ID1Completion.InternalListCodec (consCode)
open ID1Completion.InternalControlGraphSupportProof (projectionValue valueUnique)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (trans)
open ID1Completion.SourceComputabilityCompletion.Continuation20261115.OriginalBoundsRecombination (merge)
open ID1Completion.SourceComputabilityCompletion.Continuation20261116.OriginalExchangeBoundsPreservation (FoldValueProof)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalChosenAuxMeasureCombine (chosenCombine)
open NumberedWindowInternalCoverLambdaMeasureRowTargets (lambdaBump)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalScratchQueryCasesProof (queryCases)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureTargetsV1 (actualTermMeasure actualArgsMeasure)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureRowsProofV1 (exact_OpenArgsConsMeasure)
open Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureMergeProofV1 (exact_OpenBumpedMeasureMerge)
open Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureTargetsV1
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
  (exchangeImageFork exchangeImageGraphRename exchangeImageUnaryRename)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private def headBump : Program 2 := .composition lambdaBump (fun _ : Fin 1 => .projection 0)
private def parentMerge : Program 2 := .composition merge ![headBump,.projection 1]
private def queries : Fin 3 → Program 2 := ![headBump,chosenCombine,parentMerge]

private theorem withMeasures (F : Program 1)
    (h t tailScratch scratch headValue tailValue actual dense : OTerm α) (ys : Fin 3 → OTerm α)
    (head : D B Γ (unary (actualTermMeasure F) headValue h))
    (actualTail : D B Γ (unary (actualArgsMeasure F) tailValue t))
    (denseTail : D B Γ (unary (denseArgsMeasure F) tailValue tailScratch))
    (cell : D B Γ (programGraph consCode scratch ![h,tailScratch]))
    (sparse : D B Γ (unary (actualArgsMeasure F) actual (rawCons h t)))
    (packed : D B Γ (unary (denseArgsMeasure F) dense scratch))
    (reports : ∀ i, D B Γ (programGraph (queries i) (ys i) ![headValue,tailValue])) :
    D B Γ (eqn actual dense) := by
  let tape : Fin 2 → OTerm α := ![headValue,tailValue]
  have bump := unaryRecover lambdaBump (.projection 0) (ys 0) headValue tape
    (reports 0) (projectionValue 0 tape)
  have bumpedHead : D B Γ (unary (denseArgumentWeight F) (ys 0) h) :=
    unaryValue lambdaBump (actualTermMeasure F) (ys 0) headValue ![h] bump head
  have combine : D B Γ (programGraph chosenCombine (ys 1) tape) := reports 1
  have mergeRow := binaryRecover merge headBump (.projection 1) (ys 2) (ys 0) tailValue
    tape (reports 2) (reports 0) (projectionValue 1 tape)
  have left := exact_OpenArgsConsMeasure F B α Γ h t headValue tailValue (ys 1) head actualTail combine
  have right := FoldValueProof.cons (denseArgumentWeight F) scratch h tailScratch tailValue (ys 0) (ys 2)
    cell denseTail bumpedHead mergeRow
  obtain ⟨first⟩ := valueUnique (actualArgsMeasure F) actual (ys 1) ![rawCons h t] sparse left
  obtain ⟨same⟩ := exact_OpenBumpedMeasureMerge B α Γ headValue tailValue (ys 0) (ys 1) (ys 2)
    bump combine mergeRow
  obtain ⟨last⟩ := valueUnique (denseArgsMeasure F) (ys 2) dense ![scratch] right packed
  exact ⟨trans first (trans same last)⟩

theorem exact_DenseArgsMeasureCons (F : Program 1)
    (h t tailScratch scratch headValue tailValue actual dense : OTerm α)
    (head : D B Γ (unary (actualTermMeasure F) headValue h))
    (actualTail : D B Γ (unary (actualArgsMeasure F) tailValue t))
    (denseTail : D B Γ (unary (denseArgsMeasure F) tailValue tailScratch))
    (cell : D B Γ (programGraph consCode scratch ![h,tailScratch]))
    (sparse : D B Γ (unary (actualArgsMeasure F) actual (rawCons h t)))
    (packed : D B Γ (unary (denseArgsMeasure F) dense scratch)) :
    D B Γ (eqn actual dense) := by
  apply queryCases queries ![headValue,tailValue] (eqn actual dense)
  intro β j ys Δ keep reports
  have hd := exchangeImageFork j Δ keep head
  have st := exchangeImageFork j Δ keep actualTail
  have dt := exchangeImageFork j Δ keep denseTail
  have sc := exchangeImageFork j Δ keep sparse
  have dc := exchangeImageFork j Δ keep packed
  have cs := exchangeImageFork j Δ keep cell
  simp only [exchangeImageUnaryRename,rawConsRename] at hd st dt sc dc
  simp only [exchangeImageGraphRename] at cs
  simp only [binaryInputsRename] at reports
  rw [eqnRelabel]
  exact withMeasures F (h.relabel j) (t.relabel j) (tailScratch.relabel j) (scratch.relabel j)
    (headValue.relabel j) (tailValue.relabel j) (actual.relabel j) (dense.relabel j) ys hd st dt cs sc dc reports

#print axioms exact_DenseArgsMeasureCons

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureConsProofV1
