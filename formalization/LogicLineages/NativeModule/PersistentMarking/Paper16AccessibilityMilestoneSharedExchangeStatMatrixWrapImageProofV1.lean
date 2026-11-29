module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatMatrixWrapTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatMatrixWrapRowsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatMatrixWrapImageProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalAdditionLawsProof (add)
open ID1Completion.InternalControlGraphSupportProof (programRename compositionValue successorValue valueUnique outputTransport)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalOriginalOrderSyntaxProof (addRelabel)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSupportProof (cancelSuc)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralTypedContextMemoProof (selectedContextMemo)
open NumberedWindowInternalSparseDirectedRounds (poolLength)
open NumberedWindowInternalSparseFieldCell (cellHead)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename tripleInputsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1 (matrixColumnReportRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1 (singletonMatrixStage singletonMatrixValue)
open Paper16AccessibilityMilestoneSharedExchangeStatMatrixWrapRowsProofV1 (exact_OpenStatWrapMatrixForward)
open Paper16AccessibilityMilestoneSharedExchangeStatMatrixWrapTargetsV2
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andI)
open Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapProofV1 (statLambdaWrapRename)
open Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapTargetsV1 (statLambdaWrap statLambdaWrapGraph)

attribute [local irreducible] programGraph statLambdaWrap singletonMatrixValue

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem wrapFormula (out binders leaf : OTerm α) :
    statLambdaWrapGraph out binders leaf = programGraph statLambdaWrap out ![binders,leaf] := by
  unfold statLambdaWrapGraph statLambdaWrap ID1Completion.InternalRawListRecursion.recGraph
  congr 1

private def matrixTermValue (M : Program 3) : Program 3 :=
  .composition cellHead (fun _ : Fin 1 => selectedContextMemo (singletonMatrixStage M))

private theorem fromTerminal (M : Program 3) (arg depth leaf mapped : OTerm α)
    (seen : D B Γ (programGraph (matrixTermValue M) mapped ![arg,depth,leaf])) :
    D B Γ (matrixColumnReport true M arg depth leaf mapped) := by
  unfold matrixColumnReport singletonMatrixValue
  simp only [if_true]
  apply compositionValue .succ (fun _ : Fin 1 => matrixTermValue M) (suc mapped)
    ![arg,depth,leaf] ![mapped] (successorValue ![mapped])
  intro index
  obtain rfl := Fin.eq_zero index
  exact seen

set_option Elab.async false in
set_option maxHeartbeats 300000 in
theorem exact_OpenStatWrapMatrixImage : OpenStatWrapMatrixImage := by
  intro M B α Γ binders arg depth raw leaf image count goal wrap length run finish
  apply programCases (matrixTermValue M) ![arg,add depth count,leaf] goal
  intro β j Δ mapped keep leafValue
  have leafValue' : D B Δ (programGraph (matrixTermValue M) mapped
      ![arg.relabel j,add (depth.relabel j) (count.relabel j),leaf.relabel j]) := by
    simpa only [tripleInputsRename,addRelabel] using leafValue
  apply programCases statLambdaWrap ![binders.relabel j,mapped] (goal.relabel j)
  intro γ k Θ made stay traced
  let ren := k ∘ j
  have all (f : Formula α) (mem : f ∈ Γ) : f.relabel ren ∈ Θ := by
    simpa only [ren,formulaRelabelComposition] using stay _ (keep f mem)
  let bs := binders.relabel ren
  let a := arg.relabel ren
  let d := depth.relabel ren
  let q := raw.relabel ren
  let l := leaf.relabel ren
  let img := image.relabel ren
  let n := count.relabel ren
  let b := mapped.relabel k
  have terminal : D B Θ (programGraph (matrixTermValue M) b ![a,add d n,l]) := by
    simpa only [programRename,tripleInputsRename,addRelabel,a,d,n,l,b,ren,Term.relabel_relabel]
      using renameInto leafValue' k Θ stay
  have tailRun : D B Θ (matrixColumnReport true M a (add d n) l b) :=
    fromTerminal M a (add d n) l b terminal
  have oldWrap : D B Θ (statLambdaWrapGraph q bs l) := by
    simpa only [statLambdaWrapRename,bs,q,l] using renameInto wrap ren Θ all
  have len : D B Θ (unary poolLength n bs) := by
    simpa only [unaryRename,bs,n] using renameInto length ren Θ all
  have newGraph : D B Θ (programGraph statLambdaWrap made ![bs,b]) := by
    simpa only [binaryInputsRename,bs,b,ren,Term.relabel_relabel] using traced
  have newWrap : D B Θ (statLambdaWrapGraph made bs b) := by
    simpa only [wrapFormula] using newGraph
  have computed : D B Θ (matrixColumnReport true M a d q made) :=
    exact_OpenStatWrapMatrixForward M B γ Θ bs a d q l made b n (andI oldWrap (andI newWrap (andI len tailRun)))
  have actual : D B Θ (matrixColumnReport true M a d q img) := by
    simpa only [matrixColumnReportRename,a,d,q,img] using renameInto run ren Θ all
  have same := valueUnique (singletonMatrixValue M) (suc made) (suc img) ![a,d,q] computed actual
  have fixed : D B Θ (statLambdaWrapGraph img bs b) := by
    rw [wrapFormula]
    exact outputTransport statLambdaWrap made img ![bs,b] (same.map cancelSuc) newGraph
  rw [formulaRelabelComposition]
  exact finish γ ren Θ b all fixed tailRun

#print axioms exact_OpenStatWrapMatrixImage

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatMatrixWrapImageProofV1
