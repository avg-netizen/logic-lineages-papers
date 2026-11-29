module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFAbsSelectedBetaTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsBetaOutputProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaFunctionReadProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNumberedLayerOpenDataProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralReportedAuxiliaryProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenNodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRoundObservationSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.GuardedSourceSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof

/-! Frozen target SHA-256 caa5b428ea806bca2601ed7b9a6c240a5856faebeb68b420205f2df24968246b. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFAbsSelectedBetaProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open ID1Completion.InternalApplicationCertificateConstructors (graph2)
open ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof (graph2Rename)
open ID1Completion.InternalApplicationValidityStackAppend (append)
open ID1Completion.InternalControlGraphSupportProof (programRename valueUnique)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalListCodecSupportProof (consGraph consGraphRename)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSupportProof (cancelSuc)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalCoverNumberedLayerOpenDataProof (numberedRename)
open NumberedWindowInternalCoverNumberedLayerTargets (numberedTerm)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalLiteralReportedAuxiliaryProof (leastRawMove)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename parserRename)
open NumberedWindowInternalSparsePathEnvelope (field)
open NumberedWindowInternalSparsePathEnvelopeOpenNodeProof (packedNode)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody rawConsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseRoundObservationSyntaxProof (observedRename)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsBetaOutputProofV1 (exact_FAbsBetaOutput)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsOpenTargetsV1 (fAbsLambdaTerm)
open Paper16AccessibilityMilestoneSharedExchangeBetaFunctionReadProofV1 (exact_OpenPositiveLambdaBetaBodyReports)
open Paper16AccessibilityMilestoneWrappedJoinedFAbsSelectedBetaTargetsV1
open SourceComputabilityFormulaSupportProof (numeral)

attribute [local irreducible] programGraph

private theorem lambdaRename {α β : Type} (f d c l bs es : OTerm α) (j : α → β) :
    (fAbsLambdaTerm f d c l bs es).relabel j =
      fAbsLambdaTerm (f.relabel j) (d.relabel j) (c.relabel j) (l.relabel j) (bs.relabel j) (es.relabel j) := by
  simp only [fAbsLambdaTerm,packedBody,rawConsRename,numeralRename,zRelabel]

theorem exact_OpenFAbsSelectedBetaResult : OpenFAbsSelectedBetaResult := by
  intro V H L B α Γ ctx f oldTy dom cod label bs es raisedBs raisedEs fullEs arg old lifted whole binder selected
    goal U lambda input accepted use
  apply exact_FAbsBetaOutput V H B α Γ f oldTy dom cod label bs es raisedBs raisedEs fullEs arg
    old lifted whole binder goal input
  intro β j Δ inserted joined extraRaw keep cell splice parsed computed
  let body := numberedTerm (f.relabel j) (cod.relabel j) (label.relabel j) (raisedBs.relabel j) (fullEs.relabel j)
  let fn := fAbsLambdaTerm (f.relabel j) (dom.relabel j) (cod.relabel j)
    (label.relabel j) (raisedBs.relabel j) (fullEs.relabel j)
  have head : D B Δ (unary (literal 1 2) (numeral 2) fn) := literalGraph 2 ![fn]
  have bodyField : D B Δ (unary (field 1) body fn) :=
    (packedNode (literal 1 2) (numeral 2) [dom.relabel j,body] head).2.2.1
  have report := renameInto accepted j Δ keep
  simp only [lambda,observedRename,sucRelabel,lambdaRename] at report
  apply exact_OpenPositiveLambdaBetaBodyReports U L B β Δ (ctx.relabel j) (dom.relabel j) (cod.relabel j)
    (arg.relabel j) fn body (selected.relabel j) (goal.relabel j) bodyField report
  intro γ k Ω image stay active least
  let m := k ∘ j
  have all (p : Formula α) (retained : p ∈ Γ) : p.relabel m ∈ Ω := by
    simpa only [m,formulaRelabelComposition] using stay _ (keep p retained)
  let out := numberedTerm (f.relabel m) (cod.relabel m) (label.relabel m) (bs.relabel m) (extraRaw.relabel k)
  have output := renameInto computed k Ω stay
  simp only [programRename,binaryInputsRename,sucRelabel,numberedRename,Term.relabel_relabel] at output
  have exactActive := active
  simp only [body,numberedRename,Term.relabel_relabel] at exactActive
  have same := (valueUnique U (suc image) (suc out)
    ![arg.relabel m,numberedTerm (f.relabel m) (cod.relabel m) (label.relabel m)
      (raisedBs.relabel m) (fullEs.relabel m)] exactActive output).map cancelSuc
  have exactLeast := leastRawMove L ((ctx.relabel j).relabel k) ((cod.relabel j).relabel k)
    image out (suc ((selected.relabel j).relabel k)) same least
  have inserted' := renameInto cell k Ω stay
  simp only [consGraphRename,Term.relabel_relabel,zRelabel] at inserted'
  have joined' := renameInto splice k Ω stay
  change D B Ω ((graph2 append joined (old.relabel j) inserted).relabel k) at joined'
  simp only [graph2Rename,Term.relabel_relabel] at joined'
  have parsed' := renameInto parsed k Ω stay
  simp only [parserRename,sucRelabel] at parsed'
  rw [formulaRelabelComposition]
  exact use γ m Ω (inserted.relabel k) (joined.relabel k) (extraRaw.relabel k) all
    inserted' joined' parsed' (by simpa only [m,out,Term.relabel_relabel] using exactLeast)

#print axioms exact_OpenFAbsSelectedBetaResult

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFAbsSelectedBetaProofV1
