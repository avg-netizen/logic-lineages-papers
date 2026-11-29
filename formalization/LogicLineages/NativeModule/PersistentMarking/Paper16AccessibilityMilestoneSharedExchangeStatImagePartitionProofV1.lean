module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatImagePartitionTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatLexicalParseProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatTypedParentArgsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatParentMatrixProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatMatrixPartitionProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixLambdaProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNumberedLayerOpenDataProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedGrammarOrdinaryOwnTermPartProof
import LogicLineages.PersistentMarking.NumberedWindowInternalScratchAppendOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePassWindowSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatImagePartitionProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalOriginalOrderSyntaxProof (orderRename)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel suc z sucRelabel zRelabel)
open NumberedWindowInternalCoverNumberedLayerOpenDataProof (numberedRename)
open NumberedWindowInternalCoverSelectedGrammarOrdinaryOwnTermPartProof (ordinaryRename)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalScratchAppendOpenSyntaxProof (appendRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename parserRename)
open NumberedWindowInternalSparsePassWindowSyntaxProof (windowRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixLambdaProofV1 (lexicalReportRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1 (matrixColumnReportRename)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (markInput labelOutput)
open Paper16AccessibilityMilestoneSharedExchangeStatImagePartitionTargetsV1
open Paper16AccessibilityMilestoneSharedExchangeStatLexicalParseProofV1 (exact_OpenStatLexicalParsedPayload)
open Paper16AccessibilityMilestoneSharedExchangeStatMatrixPartitionProofV1 (exact_OpenStatMatrixPartitionImages)
open Paper16AccessibilityMilestoneSharedExchangeStatParentMatrixProofV1 (exact_OpenStatParentMatrixImages)
open Paper16AccessibilityMilestoneSharedExchangeStatTypedParentArgsProofV1 (exact_OpenStatTypedParentArgsAtEquations)
open Paper16AccessibilityMilestoneWrappedJoinedStatBagsTargetsV1 (PhysicalStatBags)

attribute [local irreducible] programGraph

private theorem labelRename {α β : Type} (f stored stamp base extras : OTerm α) (j : α → β) :
    (labelOutput f stored stamp base extras).relabel j =
      labelOutput (f.relabel j) (stored.relabel j) (stamp.relabel j) (base.relabel j) (extras.relabel j) :=
  numberedRename f stored stamp base extras j

private theorem markRename {α β : Type} (f args : OTerm α) (j : α → β) :
    (markInput f args).relabel j = markInput (f.relabel j) (args.relabel j) :=
  ordinaryRename f args j

private theorem keepCompose {α β γ : Type} {Γ : List (Formula α)} {Δ : List (Formula β)}
    {Θ : List (Formula γ)} {j : α → β} {k : β → γ}
    (retain : ∀ p ∈ Γ, p.relabel j ∈ Δ) (stay : ∀ p ∈ Δ, p.relabel k ∈ Θ) :
    ∀ p ∈ Γ, p.relabel (k ∘ j) ∈ Θ := by
  intro p mem
  simpa only [formulaRelabelComposition] using stay _ (retain p mem)

private theorem moveBags {B : Positive (Fin 1)} {α β : Type} {Γ : List (Formula α)}
    (src dst removed left right : OTerm α) (j : α → β) (Δ : List (Formula β))
    (keep : ∀ p ∈ Γ, p.relabel j ∈ Δ) (reported : PhysicalStatBags B Γ src dst removed left right) :
    PhysicalStatBags B Δ (src.relabel j) (dst.relabel j) (removed.relabel j)
      (left.relabel j) (right.relabel j) := by
  constructor
  · simpa only [programRename,binaryInputsRename,sucRelabel,zRelabel] using
      renameInto reported.sourcePermutation j Δ keep
  · simpa only [programRename,binaryInputsRename,sucRelabel,zRelabel] using
      renameInto reported.targetPermutation j Δ keep
  · simpa only [orderRename,zRelabel] using renameInto reported.nonemptyRemoval j Δ keep

set_option Elab.async false in
set_option maxHeartbeats 680000 in
theorem exact_OpenStatImageTypedPartition : OpenStatImageTypedPartition := by
  intro S K F Decl DA R TV HV fallback s baseM Q Pl Pa V headers M B α Γ arg depth srcCtx dstCtx
    ty q r left right f stored stamp base extras g args kept removed added src dst ks rs ads
    joinedSource joinedTarget goal sourceQ targetQ leftQ rightQ sourceShape targetShape leftCol rightCol reads bags use
  apply exact_OpenStatTypedParentArgsAtEquations S K F Decl DA R TV HV fallback headers B α Γ
    srcCtx ty q r f stored stamp base extras g args goal sourceQ targetQ sourceShape targetShape
  intro β j Δ originalBaseTy originalArgsTy keep oldBase oldArgs
  have sourceParse := exact_OpenStatLexicalParsedPayload s F Decl DA R TV HV B β Δ
    (srcCtx.relabel j) (base.relabel j) originalBaseTy (src.relabel j) oldBase
    (by simpa only [unaryRename] using renameInto reads.source j Δ keep)
  have targetParse := exact_OpenStatLexicalParsedPayload s F Decl DA R TV HV B β Δ
    (srcCtx.relabel j) (args.relabel j) originalArgsTy (dst.relabel j) oldArgs
    (by simpa only [unaryRename] using renameInto reads.targetList j Δ keep)
  refine exact_OpenStatParentMatrixImages M B β Δ (arg.relabel j) (depth.relabel j) (q.relabel j) (r.relabel j)
    (left.relabel j) (right.relabel j) (f.relabel j) (stored.relabel j) (stamp.relabel j)
    (base.relabel j) (extras.relabel j) (g.relabel j) (args.relabel j)
    (goal.relabel j)
    (by simpa only [eqnRelabel,labelRename,sucRelabel] using renameInto sourceShape j Δ keep)
    (by simpa only [eqnRelabel,markRename] using renameInto targetShape j Δ keep)
    (by simpa only [matrixColumnReportRename] using renameInto leftCol j Δ keep)
    (by simpa only [matrixColumnReportRename] using renameInto rightCol j Δ keep) ?_
  intro γ k Θ mappedBase mappedExtras mappedArgs stay mapBase mapExtra mapArgs imageLeft imageRight
  let jk := k ∘ j
  have kept' := keepCompose keep stay
  rw [formulaRelabelComposition]
  refine exact_OpenStatTypedParentArgsAtEquations S K F Decl DA R TV HV fallback headers B γ Θ
    (dstCtx.relabel jk) (ty.relabel jk) (left.relabel jk) (right.relabel jk) (f.relabel jk)
    (stored.relabel jk) (stamp.relabel jk) mappedBase mappedExtras (g.relabel jk) mappedArgs (goal.relabel jk)
    (by simpa only [windowRename] using renameInto leftQ jk Θ kept')
    (by simpa only [windowRename] using renameInto rightQ jk Θ kept')
    (by simpa only [jk,Term.relabel_relabel] using imageLeft)
    (by simpa only [jk,Term.relabel_relabel] using imageRight) ?_
  intro δ l Ξ baseTy argsTy carry baseTyped argsTyped
  let both := l ∘ k
  let ren := l ∘ jk
  have keepLocal := keepCompose stay carry
  have keepGlobal := keepCompose kept' carry
  rw [formulaRelabelComposition]
  refine exact_OpenStatMatrixPartitionImages M B δ Ξ (arg.relabel ren) (depth.relabel ren)
    (base.relabel ren) (args.relabel ren) (mappedBase.relabel l) (mappedArgs.relabel l) (src.relabel ren) (dst.relabel ren)
    (ks.relabel ren) (rs.relabel ren) (ads.relabel ren) (joinedSource.relabel ren) (joinedTarget.relabel ren)
    (goal.relabel ren)
    (by simpa only [both,ren,jk,parserRename,sucRelabel,Term.relabel_relabel,Function.comp_assoc] using
      renameInto sourceParse both Ξ keepLocal)
    (by simpa only [both,ren,jk,parserRename,sucRelabel,Term.relabel_relabel,Function.comp_assoc] using
      renameInto targetParse both Ξ keepLocal)
    (by simpa only [ren,jk,matrixColumnReportRename,Term.relabel_relabel,Function.comp_assoc] using
      renameInto mapBase l Ξ carry)
    (by simpa only [ren,jk,matrixColumnReportRename,Term.relabel_relabel,Function.comp_assoc] using
      renameInto mapArgs l Ξ carry)
    (moveBags src dst rs joinedSource joinedTarget ren Ξ keepGlobal bags)
    (by simpa only [appendRename] using renameInto reads.leftAppend ren Ξ keepGlobal)
    (by simpa only [appendRename] using renameInto reads.rightAppend ren Ξ keepGlobal) ?_
  intro ε m Final images retain parseBase parseArgs mapReports partitions positive
  let total := m ∘ ren
  let rest := m ∘ l
  have all := keepCompose keepGlobal retain
  have moveImage := keepCompose carry retain
  have expected := use ε total Final (mappedBase.relabel rest) (mappedExtras.relabel rest) (mappedArgs.relabel rest)
    (baseTy.relabel m) (argsTy.relabel m) images all
    (by simpa only [eqnRelabel,labelRename,sucRelabel,Term.relabel_relabel,total,rest,ren,jk,Function.comp_assoc] using
      renameInto imageLeft rest Final moveImage)
    (by simpa only [eqnRelabel,markRename,Term.relabel_relabel,total,rest,ren,jk,Function.comp_assoc] using
      renameInto imageRight rest Final moveImage)
    (by simpa only [lexicalReportRename,Term.relabel_relabel,total,rest,ren,jk,Function.comp_assoc] using
      renameInto baseTyped m Final retain)
    (by simpa only [lexicalReportRename,Term.relabel_relabel,total,rest,ren,jk,Function.comp_assoc] using
      renameInto argsTyped m Final retain)
    (by simpa only [rest,Term.relabel_relabel] using parseBase)
    (by simpa only [rest,Term.relabel_relabel] using parseArgs)
    (by simpa only [total,Term.relabel_relabel] using mapReports) partitions positive
  simpa only [total,formulaRelabelComposition] using expected

#print axioms exact_OpenStatImageTypedPartition

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatImagePartitionProofV1
