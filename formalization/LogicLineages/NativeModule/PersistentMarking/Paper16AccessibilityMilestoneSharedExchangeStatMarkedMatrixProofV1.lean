module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatMarkedMatrixTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatMatrixWrapImageProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatTerminalMatrixProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatMarkRunProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatPeelPrefixProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatPeelPrefixSyntaxProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatMarkedMatrixProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalAdditionLawsProof (add)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalOriginalOrderSyntaxProof (addRelabel)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (sucRelabel zRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseDirectedRounds (poolLength)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename inputsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1 (matrixColumnReportRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (Accepted)
open Paper16AccessibilityMilestoneSharedExchangeStatMarkedMatrixTargetsV1
open Paper16AccessibilityMilestoneSharedExchangeStatMatrixWrapImageProofV1 (exact_OpenStatWrapMatrixImage)
open Paper16AccessibilityMilestoneSharedExchangeStatTerminalMatrixProofV1 (exact_OpenStatTerminalMatrix)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andL andR)
open Paper16AccessibilityMilestoneWrappedJoinedStatAtomTargetsV2 (statAtomicOrdinary statAtomicNumbered)
open Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapProofV1 (statLambdaWrapRename)
open Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapTargetsV1 (statLambdaWrapGraph)
open Paper16AccessibilityMilestoneWrappedJoinedStatMarkRunProofV1 (exact_OpenStatMarkPairRun)
open Paper16AccessibilityMilestoneWrappedJoinedStatMarkRunTargetsV1 (statTerminalPair)
open Paper16AccessibilityMilestoneWrappedJoinedStatPeelPrefixProofV1 (exact_OpenStatPeelCommonPrefix)
open Paper16AccessibilityMilestoneWrappedJoinedStatPeelPrefixSyntaxProofV1 (prefixCases)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α β γ : Type} {Γ : List (Formula α)}

private theorem keepCompose {Δ : List (Formula β)} {Θ : List (Formula γ)} {j : α → β} {k : β → γ}
    (first : ∀ p ∈ Γ, p.relabel j ∈ Δ) (second : ∀ p ∈ Δ, p.relabel k ∈ Θ) :
    ∀ p ∈ Γ, p.relabel (k ∘ j) ∈ Θ := by
  intro p mem
  simpa only [formulaRelabelComposition] using second _ (first p mem)

private theorem moveWrap (q binders leaf : OTerm α) (j : α → β) (Δ : List (Formula β))
    (keep : ∀ p ∈ Γ, p.relabel j ∈ Δ) (checked : D B Γ (statLambdaWrapGraph q binders leaf)) :
    D B Δ (statLambdaWrapGraph (q.relabel j) (binders.relabel j) (leaf.relabel j)) := by
  simpa only [statLambdaWrapRename] using renameInto checked j Δ keep

private theorem moveColumn (M : Program 3) (arg depth q r : OTerm α) (j : α → β) (Δ : List (Formula β))
    (keep : ∀ p ∈ Γ, p.relabel j ∈ Δ) (checked : D B Γ (matrixColumnReport true M arg depth q r)) :
    D B Δ (matrixColumnReport true M (arg.relabel j) (depth.relabel j) (q.relabel j) (r.relabel j)) := by
  simpa only [matrixColumnReportRename] using renameInto checked j Δ keep

private theorem moveLength (binders count : OTerm α) (j : α → β) (Δ : List (Formula β))
    (keep : ∀ p ∈ Γ, p.relabel j ∈ Δ) (checked : D B Γ (unary poolLength count binders)) :
    D B Δ (unary poolLength (count.relabel j) (binders.relabel j)) := by
  simpa only [unaryRename] using renameInto checked j Δ keep

private theorem moveTerminal (Decl : Program 1) (q r : OTerm α) (j : α → β) (Δ : List (Formula β))
    (keep : ∀ p ∈ Γ, p.relabel j ∈ Δ) (checked : D B Γ (statTerminalPair Decl q r)) :
    D B Δ (statTerminalPair Decl (q.relabel j) (r.relabel j)) := by
  have shape : (statTerminalPair Decl q r).relabel j = statTerminalPair Decl (q.relabel j) (r.relabel j) := by
    change (Accepted (statAtomicOrdinary Decl) q r).relabel j ⊔ (Accepted statAtomicNumbered q r).relabel j = _
    simp only [statTerminalPair,Accepted,programRename,binaryInputsRename,sucRelabel,zRelabel]
  simpa only [shape] using renameInto checked j Δ keep

set_option maxHeartbeats 340000 in
private theorem fromPrefix (Decl : Program 1) (M : Program 3)
    (arg depth q r left right binders leafA leafB : OTerm α) (goal : Formula α)
    (qWrap : D B Γ (statLambdaWrapGraph q binders leafA))
    (rWrap : D B Γ (statLambdaWrapGraph r binders leafB))
    (terminal : D B Γ (statTerminalPair Decl leafA leafB))
    (qColumn : D B Γ (matrixColumnReport true M arg depth q left))
    (rColumn : D B Γ (matrixColumnReport true M arg depth r right))
    (finish : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (count x y : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      D B Δ (unary poolLength count (binders.relabel j)) →
      D B Δ (statLambdaWrapGraph (left.relabel j) (binders.relabel j) x) →
      D B Δ (statLambdaWrapGraph (right.relabel j) (binders.relabel j) y) →
      D B Δ (matrixColumnReport true M (arg.relabel j) (add (depth.relabel j) count) (leafA.relabel j) x) →
      D B Δ (matrixColumnReport true M (arg.relabel j) (add (depth.relabel j) count) (leafB.relabel j) y) →
      D B Δ (statTerminalPair Decl x y) → D B Δ (goal.relabel j)) : D B Γ goal := by
  apply programCases poolLength ![binders] goal
  intro β j Δ count keep inspected
  let b := binders.relabel j
  let a := arg.relabel j
  let d := depth.relabel j
  have len : D B Δ (unary poolLength count b) := by simpa only [inputsRename,b,unary] using inspected
  refine exact_OpenStatWrapMatrixImage M B β Δ b a d (q.relabel j) (leafA.relabel j)
    (left.relabel j) count (goal.relabel j) (moveWrap q binders leafA j Δ keep qWrap) len
    (moveColumn M arg depth q left j Δ keep qColumn) ?_
  intro γ k Θ x stay wrapX columnX
  let jk := k ∘ j
  have kept := keepCompose keep stay
  have len' := moveLength b count k Θ stay len
  refine exact_OpenStatWrapMatrixImage M B γ Θ (b.relabel k) (a.relabel k) (d.relabel k)
    (r.relabel jk) (leafB.relabel jk) (right.relabel jk) (count.relabel k) ((goal.relabel j).relabel k)
    ?_ len' ?_ ?_
  · simpa only [b,jk,Term.relabel_relabel] using moveWrap r binders leafB jk Θ kept rWrap
  · simpa only [a,d,jk,Term.relabel_relabel] using moveColumn M arg depth r right jk Θ kept rColumn
  · intro δ h Ξ y stay' wrapY columnY
    let ren := h ∘ jk
    let bs := binders.relabel ren
    let i := arg.relabel ren
    let n := add (depth.relabel ren) ((count.relabel k).relabel h)
    let src := leafA.relabel ren
    let dst := leafB.relabel ren
    have all := keepCompose kept stay'
    have l : D B Ξ (matrixColumnReport true M i n src (x.relabel h)) := by
      simpa only [i,n,src,a,d,ren,jk,Term.relabel_relabel,Function.comp_assoc,addRelabel] using
        moveColumn M (a.relabel k) (add (d.relabel k) (count.relabel k)) ((leafA.relabel j).relabel k)
          x h Ξ stay' columnX
    have r' : D B Ξ (matrixColumnReport true M i n dst y) := by
      simpa only [i,n,dst,a,d,ren,jk,Term.relabel_relabel,Function.comp_assoc] using columnY
    have terminal' := moveTerminal Decl leafA leafB ren Ξ all terminal
    have accepted := exact_OpenStatTerminalMatrix Decl M B δ Ξ i n src dst (x.relabel h) y terminal' l r'
    have out := finish δ ren Ξ ((count.relabel k).relabel h) (x.relabel h) y all
      (by simpa only [bs,b,ren,jk,Term.relabel_relabel,Function.comp_assoc] using
        moveLength (b.relabel k) (count.relabel k) h Ξ stay' len')
      (by simpa only [bs,b,ren,jk,Term.relabel_relabel,Function.comp_assoc] using
        moveWrap ((left.relabel j).relabel k) (b.relabel k) x h Ξ stay' wrapX)
      (by simpa only [bs,b,ren,jk,Term.relabel_relabel,Function.comp_assoc] using wrapY) l r' accepted
    simpa only [ren,jk,formulaRelabelComposition,Function.comp_assoc] using out

set_option Elab.async false in
set_option maxHeartbeats 350000 in
theorem exact_OpenStatMarkedMatrixImages : OpenStatMarkedMatrixImages := by
  intro Decl M B α Γ arg depth q r left right goal original qColumn rColumn use
  apply exact_OpenStatMarkPairRun Decl B α Γ q r goal original
  intro β j Δ start stop leafA leafB keep initial replay head tail terminal
  have peeled := exact_OpenStatPeelCommonPrefix B β Δ (q.relabel j) (q.relabel j) (r.relabel j)
    start stop leafA leafB initial replay head tail
  apply prefixCases (q.relabel j) (r.relabel j) leafA leafB (goal.relabel j) peeled
  intro γ k Θ binders stay wrapped
  let jk := k ∘ j
  have kept := keepCompose keep stay
  let arg' := arg.relabel jk
  let dep := depth.relabel jk
  let a := q.relabel jk
  let b := r.relabel jk
  let l := left.relabel jk
  let r' := right.relabel jk
  have wrapA : D B Θ (statLambdaWrapGraph a binders (leafA.relabel k)) := by
    simpa only [a,jk,Term.relabel_relabel] using andL wrapped
  have wrapB : D B Θ (statLambdaWrapGraph b binders (leafB.relabel k)) := by
    simpa only [b,jk,Term.relabel_relabel] using andR wrapped
  refine fromPrefix Decl M arg' dep a b l r' binders (leafA.relabel k) (leafB.relabel k)
    ((goal.relabel j).relabel k) wrapA wrapB (moveTerminal Decl leafA leafB k Θ stay terminal)
    (moveColumn M arg depth q left jk Θ kept qColumn) (moveColumn M arg depth r right jk Θ kept rColumn) ?_
  intro δ h Ξ count x y stay' len leftWrap rightWrap matrixA matrixB pair
  let ren := h ∘ jk
  have all := keepCompose kept stay'
  have out := use δ ren Ξ (binders.relabel h) count ((leafA.relabel k).relabel h)
    ((leafB.relabel k).relabel h) x y all len
    (by simpa only [a,ren,Term.relabel_relabel] using moveWrap a binders (leafA.relabel k) h Ξ stay' wrapA)
    (by simpa only [b,ren,Term.relabel_relabel] using moveWrap b binders (leafB.relabel k) h Ξ stay' wrapB)
    (by simpa only [l,ren,Term.relabel_relabel] using leftWrap)
    (by simpa only [r',ren,Term.relabel_relabel] using rightWrap)
    (by simpa only [arg',dep,ren,Term.relabel_relabel] using matrixA)
    (by simpa only [arg',dep,ren,Term.relabel_relabel] using matrixB) pair
  simpa only [ren,jk,formulaRelabelComposition,Function.comp_assoc] using out

#print axioms exact_OpenStatMarkedMatrixImages

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatMarkedMatrixProofV1
