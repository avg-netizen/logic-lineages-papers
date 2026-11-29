module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeCopyMatrixImagesTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEmptyArgsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedConsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedHeadsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentCopyOwnersProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCertifiedUnionProgressSupportProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNumberedLayerOpenDataProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedGrammarOrdinaryOwnTermPartProof

/-! Frozen target SHA-256 `581763bc202d830a59e1d02ad26ef42ff85419d62f622115f4a6f1a4d7ae47bf`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeCopyMatrixImagesProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalControlGraphSupportProof (valueUnique)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSupportProof (cancelSuc)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc sucRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCertifiedUnionProgressSupportProof (keepsComp)
open NumberedWindowInternalCoverNumberedLayerOpenDataProof (numberedRename)
open NumberedWindowInternalCoverSelectedGrammarOrdinaryOwnTermPartProof (ordinaryRename)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1
  (exact_MatrixColumnReports matrixColumnReportRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEmptyArgsProofV1 (exact_MatrixEmptyArgumentValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedConsProofV1 (exact_MatrixProjectedCons)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedHeadsProofV1
  (exact_MatrixProjectedNumbered exact_MatrixProjectedOrdinary)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1 (singletonMatrixValue)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput markInput)
open Paper16AccessibilityMilestoneSharedExchangeCopyMatrixImagesTargetsV1
open Paper16AccessibilityMilestoneSharedExchangeTransparentCopyOwnersProofV1 (copyOwnerListRename)
open Paper16AccessibilityMilestoneSharedExchangeTransparentCopyTargetsV1 (copyOwnerListTerm)
open SourceComputabilityFormulaSupportProof (numeral)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α β : Type} {Γ : List (Formula α)}

private theorem labelRename (f t k bs es : OTerm α) (j : α → β) :
    (labelOutput f t k bs es).relabel j =
      labelOutput (f.relabel j) (t.relabel j) (k.relabel j) (bs.relabel j) (es.relabel j) :=
  numberedRename f t k bs es j

private theorem markRename (f args : OTerm α) (j : α → β) :
    (markInput f args).relabel j = markInput (f.relabel j) (args.relabel j) :=
  ordinaryRename f args j

theorem exact_OpenMatrixCopyOwnerList : OpenMatrixCopyOwnerList := by
  intro M B α Γ input depth f k bs es mappedBase mappedExtras domains base extras
  induction domains with
  | nil =>
    exact exact_MatrixEmptyArgumentValue M B α Γ input depth
  | cons dom tail ih =>
    let ty : OTerm α := numeral dom
    exact exact_MatrixProjectedCons M B α Γ input depth
      (labelOutput f ty k bs es) (copyOwnerListTerm f k bs es tail)
      (labelOutput f ty k mappedBase mappedExtras) (copyOwnerListTerm f k mappedBase mappedExtras tail)
      (exact_MatrixProjectedNumbered M B α Γ input depth f ty k bs es mappedBase mappedExtras base extras) ih

private theorem columnSame (M : Program 3) (input depth raw actual expected : OTerm α)
    (read : D B Γ (matrixColumnReport true M input depth raw actual))
    (put : D B Γ (matrixColumnReport true M input depth raw expected)) :
    D B Γ (eqn actual expected) :=
  (valueUnique (singletonMatrixValue M) (suc actual) (suc expected) ![input,depth,raw] read put).map cancelSuc

theorem exact_OpenCopyMatrixImages : OpenCopyMatrixImages := by
  intro M B α Γ input depth f t k bs es left right g domains goal source target use
  apply exact_MatrixColumnReports false M B α Γ input depth bs goal
  intro β j Δ base keep bRun
  apply exact_MatrixColumnReports false M B β Δ (input.relabel j) (depth.relabel j)
    (es.relabel j) (goal.relabel j)
  intro γ l Θ extras stay eRun
  let m := l ∘ j
  let a := input.relabel m
  let d := depth.relabel m
  let h := f.relabel m
  let h' := g.relabel m
  let t' := t.relabel m
  let stamp := k.relabel m
  let u := bs.relabel m
  let v := es.relabel m
  let p := base.relabel l
  let survive := keepsComp Γ Δ Θ j l keep stay
  have initial := renameInto source m Θ survive
  have final := renameInto target m Θ survive
  simp only [matrixColumnReportRename,labelRename,sucRelabel] at initial
  simp only [matrixColumnReportRename,markRename,copyOwnerListRename] at final
  have baseAt : D B Θ (matrixColumnReport false M a d u p) := by
    simpa only [a,d,u,p,m,matrixColumnReportRename,Term.relabel_relabel] using renameInto bRun l Θ stay
  have extrasAt : D B Θ (matrixColumnReport false M a d v extras) := by
    simpa only [a,d,v,m,Term.relabel_relabel] using eRun
  have numbered := exact_MatrixProjectedNumbered M B γ Θ a d h t' (suc stamp) u v p extras baseAt extrasAt
  have copied := exact_OpenMatrixCopyOwnerList M B γ Θ a d h stamp u v p extras domains baseAt extrasAt
  let oldArgs := copyOwnerListTerm h stamp u v domains
  let newArgs := copyOwnerListTerm h stamp p extras domains
  have ordinary := exact_MatrixProjectedOrdinary M B γ Θ a d h' oldArgs newArgs copied
  have one := columnSame M a d (labelOutput h t' (suc stamp) u v) (left.relabel m)
    (labelOutput h t' (suc stamp) p extras) initial numbered
  have two := columnSame M a d (markInput h' oldArgs) (right.relabel m) (markInput h' newArgs) final ordinary
  rw [formulaRelabelComposition]
  exact use γ m Θ p extras survive baseAt extrasAt one two

#print axioms exact_OpenMatrixCopyOwnerList
#print axioms exact_OpenCopyMatrixImages

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeCopyMatrixImagesProofV1
