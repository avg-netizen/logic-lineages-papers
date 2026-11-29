module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixLabelImagesTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedHeadsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEmptyArgsProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedGrammarOrdinaryOwnTermPartProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNumberedLayerOpenDataProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixLabelImagesProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalControlGraphSupportProof (valueUnique)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (cancelSuc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (z suc)
open NumberedWindowInternalCoverSelectedGrammarOrdinaryOwnTermPartProof (ordinaryRename)
open NumberedWindowInternalCoverNumberedLayerOpenDataProof (numberedRename)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (markInput labelOutput)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1 (singletonMatrixValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1
  (matrixColumnReportRename exact_MatrixColumnReports)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedHeadsProofV1
  (exact_MatrixProjectedOrdinary exact_MatrixProjectedNumbered)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEmptyArgsProofV1 (exact_MatrixEmptyArgumentValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixLabelImagesTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α β : Type} {Γ : List (Formula α)}

private theorem markRename (f a : OTerm α) (j : α → β) :
    (markInput f a).relabel j = markInput (f.relabel j) (a.relabel j) :=
  ordinaryRename f a j

private theorem labelRename (f t k a e : OTerm α) (j : α → β) :
    (labelOutput f t k a e).relabel j =
      labelOutput (f.relabel j) (t.relabel j) (k.relabel j) (a.relabel j) (e.relabel j) :=
  numberedRename f t k a e j

private theorem resultUnique (G : Program 3) (input depth raw actual expected : OTerm α)
    (first : D B Γ (matrixColumnReport true G input depth raw actual))
    (second : D B Γ (programGraph (singletonMatrixValue G) (suc expected) ![input,depth,raw])) :
    D B Γ (eqn actual expected) := by
  change D B Γ (programGraph (singletonMatrixValue G) (suc actual) ![input,depth,raw]) at first
  exact (valueUnique (singletonMatrixValue G) (suc actual) (suc expected) ![input,depth,raw]
    first second).map cancelSuc

set_option maxHeartbeats 410000 in
theorem exact_OpenMatrixMarkImages : OpenMatrixMarkImages := by
  intro G B α Γ input depth head ty k base left right goal before after use
  apply exact_MatrixColumnReports false G B α Γ input depth base goal
  intro β j Δ mapped keep list
  let a := input.relabel j
  let d := depth.relabel j
  let h := head.relabel j
  let t := ty.relabel j
  let i := k.relabel j
  let bs := base.relabel j
  have first := renameInto before j Δ keep
  have second := renameInto after j Δ keep
  simp only [matrixColumnReportRename,markRename] at first
  simp only [matrixColumnReportRename,labelRename,zRelabel] at second
  have q := exact_MatrixProjectedOrdinary G B β Δ a d h bs mapped list
  have r := exact_MatrixProjectedNumbered G B β Δ a d h t i bs z mapped z
    list (exact_MatrixEmptyArgumentValue G B β Δ a d)
  exact use β j Δ mapped keep list
    (resultUnique G a d (markInput h bs) (left.relabel j) (markInput h mapped) first q)
    (resultUnique G a d (labelOutput h t i bs z) (right.relabel j) (labelOutput h t i mapped z) second r)

set_option maxHeartbeats 580000 in
theorem exact_OpenMatrixLowerImages : OpenMatrixLowerImages := by
  intro G B α Γ input depth head ty k base extras left right goal before after use
  apply exact_MatrixColumnReports false G B α Γ input depth base goal
  intro β j Δ mapped keep list
  apply exact_MatrixColumnReports false G B β Δ (input.relabel j) (depth.relabel j)
    (extras.relabel j) (goal.relabel j)
  intro γ h Ξ mappedExtra stay extra
  let m := h ∘ j
  let a := input.relabel m
  let d := depth.relabel m
  let f := head.relabel m
  let t := ty.relabel m
  let i := k.relabel m
  let bs := base.relabel m
  let es := extras.relabel m
  have retain : ∀ F ∈ Γ, F.relabel m ∈ Ξ := by
    intro F mem
    exact (formulaRelabelComposition j h F) ▸ stay (F.relabel j) (keep F mem)
  have first := renameInto before m Ξ retain
  have second := renameInto after m Ξ retain
  have baseAt := renameInto list h Ξ stay
  simp only [matrixColumnReportRename,labelRename,sucRelabel] at first second
  simp only [matrixColumnReportRename,Term.relabel_relabel] at baseAt
  simp only [Term.relabel_relabel] at extra
  have q := exact_MatrixProjectedNumbered G B γ Ξ a d f t (suc i) bs es (mapped.relabel h)
    mappedExtra baseAt extra
  have r := exact_MatrixProjectedNumbered G B γ Ξ a d f t i bs es (mapped.relabel h)
    mappedExtra baseAt extra
  rw [formulaRelabelComposition]
  exact use γ m Ξ (mapped.relabel h) mappedExtra retain baseAt extra
    (resultUnique G a d (labelOutput f t (suc i) bs es) (left.relabel m)
      (labelOutput f t (suc i) (mapped.relabel h) mappedExtra) first q)
    (resultUnique G a d (labelOutput f t i bs es) (right.relabel m)
      (labelOutput f t i (mapped.relabel h) mappedExtra) second r)

#print axioms exact_OpenMatrixMarkImages
#print axioms exact_OpenMatrixLowerImages

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixLabelImagesProofV1
