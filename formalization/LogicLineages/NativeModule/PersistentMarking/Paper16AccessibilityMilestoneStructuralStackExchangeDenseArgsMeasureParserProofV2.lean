module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureTargetsV3
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureConsProofV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureInductionTargetsV3
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureInductionScopeProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasureLeavesProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseParserPositiveCasesProof
import LogicLineages.PersistentMarking.NumberedWindowInternalScratchQueryCasesProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationValidityStackAppendInductionCoreProof
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureFoldValueProofV1

/-! The actual sparse argument program equals the dense weighted fold at
the successful original parser result. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureParserProofV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalApplicationCertificateConstructorsSupportProof (unaryRecover)
open ID1Completion.InternalApplicationValidityStackAppendInductionCoreProof (withHyp)
open ID1Completion.InternalControlGraphSupportProof (outputTransport projectionValue valueUnique)
open ID1Completion.InternalListCodec (consCode)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF orderRename)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel suc z sucRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (trans)
open Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureFoldValueProofV1 (exact_DenseArgumentFoldNil)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalScratchQueryCasesProof (queryCases)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (parserRename tripleInputsRename)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalSparseParserPositiveCasesProof (exact_OriginalPositiveSparseParserCases)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureLeavesProofV1 (exact_OpenEmptyArgsMeasure)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureTargetsV1 (actualTermMeasure actualArgsMeasure)
open Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureConsProofV2 (exact_DenseArgsMeasureCons)
open Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureInductionTargetsV3
open Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureInductionScopeProofV2
  (measureBelowRename exact_SmallerDenseArgsMeasure exact_DenseArgsMeasureInduction)
open Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureTargetsV3
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
  (exchangeImageFork exchangeImageGraphRename exchangeImageUnaryRename exchangeImageUnaryTape)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private def queries (F : Program 1) : Fin 3 → Program 3 := ![
  .composition (actualTermMeasure F) (fun _ : Fin 1 => .projection 0),
  .composition (actualArgsMeasure F) (fun _ : Fin 1 => .projection 1),
  .composition (denseArgsMeasure F) (fun _ : Fin 1 => .projection 2)]

private theorem consMeasurements (F : Program 1) (key h t tailScratch scratch actual dense : OTerm α)
    (prior : D B Γ (measureBelow F key))
    (low : D B Γ (ltF t key))
    (parsed : D B Γ (parserGraph (suc tailScratch) t))
    (cell : D B Γ (programGraph consCode scratch ![h,tailScratch]))
    (sparse : D B Γ (unary (actualArgsMeasure F) actual (rawCons h t)))
    (packed : D B Γ (unary (denseArgsMeasure F) dense scratch)) :
    D B Γ (eqn actual dense) := by
  apply queryCases (queries F) ![h,t,tailScratch] (eqn actual dense)
  intro β j ys Δ keep reports
  let x := h.relabel j
  let y := t.relabel j
  let d := tailScratch.relabel j
  let inputs : Fin 3 → OTerm β := ![x,y,d]
  simp only [tripleInputsRename] at reports
  let m := ys 1
  let n := ys 2
  have head := unaryRecover (actualTermMeasure F) (.projection 0) (ys 0) x inputs
    (reports 0) (projectionValue 0 inputs)
  have atTail := unaryRecover (actualArgsMeasure F) (.projection 1) m y inputs
    (reports 1) (projectionValue 1 inputs)
  have atDense := unaryRecover (denseArgsMeasure F) (.projection 2) n d inputs
    (reports 2) (projectionValue 2 inputs)
  have previous := exchangeImageFork j Δ keep prior
  have less := exchangeImageFork j Δ keep low
  have ps := exchangeImageFork j Δ keep parsed
  have cc := exchangeImageFork j Δ keep cell
  have ar := exchangeImageFork j Δ keep sparse
  have dr := exchangeImageFork j Δ keep packed
  simp only [measureBelowRename] at previous
  simp only [orderRename] at less
  simp only [parserRename,sucRelabel] at ps
  simp only [exchangeImageGraphRename] at cc
  simp only [exchangeImageUnaryRename,rawConsRename] at ar dr
  have same := exact_SmallerDenseArgsMeasure F y (key.relabel j) d m n previous less ps atTail atDense
  have shared := outputTransport (denseArgsMeasure F) n m ![d] (same.map ID1Completion.InternalTagArithmeticSupportProof.symm)
    atDense
  rw [eqnRelabel]
  exact exact_DenseArgsMeasureCons F x y d (scratch.relabel j) (ys 0) m (actual.relabel j) (dense.relabel j)
    head atTail shared cc ar dr

private theorem nilMeasurements (F : Program 1) (raw scratch actual dense : OTerm α)
    (sparse : D B Γ (unary (actualArgsMeasure F) actual raw))
    (packed : D B Γ (unary (denseArgsMeasure F) dense scratch))
    (sn : D B (eqn raw z :: Γ) (eqn scratch z)) :
    D B (eqn raw z :: Γ) (eqn actual dense) := by
  let Δ := eqn raw z :: Γ
  have atZero : D B Δ (eqn raw z) := ⟨.hypothesis List.mem_cons_self⟩
  have a := exchangeImageUnaryTape (actualArgsMeasure F) raw z actual atZero (withHyp sparse (eqn raw z))
  have b := exchangeImageUnaryTape (denseArgsMeasure F) scratch z dense sn (withHyp packed (eqn raw z))
  obtain ⟨l⟩ := valueUnique (actualArgsMeasure F) actual z ![z] a (exact_OpenEmptyArgsMeasure F B α Δ)
  obtain ⟨r⟩ := valueUnique (denseArgsMeasure F) z dense ![z] (exact_DenseArgumentFoldNil (denseArgumentWeight F)) b
  exact ⟨trans l r⟩

theorem exact_DenseArgsMeasureStep : DenseArgsMeasureStep := by
  intro F B α Γ raw scratch actual dense prior parsed sparse packed
  apply exact_OriginalPositiveSparseParserCases raw scratch (eqn actual dense) parsed
  · exact nilMeasurements F raw scratch actual dense sparse packed
  · intro β j Δ h t tailScratch keep _ _ same low tail cell
    have previous := exchangeImageFork j Δ keep prior
    have a := exchangeImageFork j Δ keep sparse
    have d := exchangeImageFork j Δ keep packed
    simp only [measureBelowRename] at previous
    simp only [exchangeImageUnaryRename] at a d
    have ar := exchangeImageUnaryTape (actualArgsMeasure F) (raw.relabel j) (rawCons h t) (actual.relabel j) same a
    rw [eqnRelabel]
    exact consMeasurements F (raw.relabel j) h t tailScratch (scratch.relabel j) (actual.relabel j)
      (dense.relabel j) previous low tail cell ar d

theorem exact_OpenActualDenseArgsMeasure : OpenActualDenseArgsMeasure :=
  exact_DenseArgsMeasureInduction exact_DenseArgsMeasureStep

#print axioms exact_DenseArgsMeasureStep
#print axioms exact_OpenActualDenseArgsMeasure

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureParserProofV2
