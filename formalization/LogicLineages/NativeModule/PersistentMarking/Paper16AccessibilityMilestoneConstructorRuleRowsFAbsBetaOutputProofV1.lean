module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsBetaOutputTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsCancelProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsSpliceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixOpenProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedHeadsProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalRawRepackCasesProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNamedLeavesOpenDataProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNumberedLayerOpenDataProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBetaInstallationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsBetaOutputProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalApplicationCertificateConstructors (graph2 graph3)
open ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof (graph2Rename graph3Rename)
open ID1Completion.InternalApplicationValidityStackAppend (append)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalListCodec (consCode)
open ID1Completion.InternalListCodecSupportProof (consGraph consGraphRename)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (sucRelabel zRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalCoverNamedLeavesOpenDataProof (namedRename)
open NumberedWindowInternalCoverNumberedLayerTargets (numberedTerm)
open NumberedWindowInternalCoverNumberedLayerOpenDataProof (numberedRename)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralSingletonBetaInstallationProof (exact_OpenZeroDepthInstance)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundInstance)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (boundTerm)
open NumberedWindowInternalLiteralSingletonShiftHitAtomsMachineProof (shiftHitLiterals)
open NumberedWindowInternalRawRepackCasesProof (exact_OriginalRawRepackCases)
open NumberedWindowInternalScratchAppendOpenTargets (appendGraph)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (parserRename binaryInputsRename)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixOpenProofV1 (exact_OpenInstalledMatrixDispatch)
open Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixTargetsV1 (matrixBetaAt matrixDepthAt)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedHeadsProofV1 (exact_MatrixProjectedNumbered)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftTargetsV1 (zeroShiftRaw)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsBetaOutputTargetsV1
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsCancelProofV1 (exact_FAbsCancelArgumentColumns)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsSpliceProofV1 (exact_FAbsExtraSplice)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem move {V : Program 1} {f ty d c l bs es bs' es' es'' arg old lifted lambda binder : OTerm α}
    (input : FAbsBetaInputs V B Γ f ty d c l bs es bs' es' es'' arg old lifted lambda binder)
    {β : Type} (j : α → β) (Δ : List (Formula β)) (keep : ∀ p ∈ Γ, p.relabel j ∈ Δ) :
    FAbsBetaInputs V B Δ (f.relabel j) (ty.relabel j) (d.relabel j) (c.relabel j) (l.relabel j)
      (bs.relabel j) (es.relabel j) (bs'.relabel j) (es'.relabel j) (es''.relabel j)
      (arg.relabel j) (old.relabel j) (lifted.relabel j) (lambda.relabel j) (binder.relabel j) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [zeroShiftRaw,graph3Rename,zRelabel,sucRelabel,numberedRename] using renameInto input.sourceZero j Δ keep
  · simpa only [unaryRename] using renameInto input.baseShift j Δ keep
  · simpa only [unaryRename] using renameInto input.extraShift j Δ keep
  · simpa only [parserRename,sucRelabel] using renameInto input.oldParse j Δ keep
  · simpa only [parserRename,sucRelabel] using renameInto input.liftedParse j Δ keep
  · simpa only [parserRename,sucRelabel] using renameInto input.lambdaParse j Δ keep
  · have cell := renameInto input.boundCell j Δ keep
    change D B Δ ((consGraph binder (namedTerm 1 d z) z).relabel j) at cell
    simp only [consGraphRename,namedRename,zRelabel] at cell
    exact cell
  · have app := renameInto input.lambdaAppend j Δ keep
    change D B Δ ((graph2 append lambda lifted binder).relabel j) at app
    simp only [graph2Rename] at app
    exact app
  · simpa only [unaryRename,sucRelabel,zRelabel] using renameInto input.typedArg j Δ keep
  · simpa only [unaryRename,sucRelabel,zRelabel,numberedRename] using renameInto input.typedBody j Δ keep

private theorem emit (V : Program 1) (H : Program 2)
    (f ty d c l bs es bs' es' es'' arg old lifted lambda binder inserted joined extraRaw : OTerm α)
    (source : FAbsBetaInputs V B Γ f ty d c l bs es bs' es' es'' arg old lifted lambda binder)
    (single : D B Γ (consGraph inserted arg z))
    (app : D B Γ (appendGraph joined old inserted))
    (parsed : D B Γ (parserGraph (suc joined) extraRaw)) :
    D B Γ (programGraph (matrixBetaAt V H) (suc (numberedTerm f c l bs extraRaw))
      ![arg,numberedTerm f c l bs' es'']) := by
  let H' := shiftHitLiterals V H
  let K := boundInstance H'
  obtain ⟨both⟩ := exact_FAbsCancelArgumentColumns H' B α Γ f ty (suc l) bs es bs' es' arg
    source.sourceZero source.baseShift source.extraShift
  have right := exact_FAbsExtraSplice H' B α Γ arg d es es' es'' extraRaw old lifted lambda joined
    binder inserted source.oldParse source.liftedParse source.lambdaParse parsed source.boundCell single
    source.lambdaAppend app ⟨Derivation.conjunctionRight both⟩
  have matrix := exact_MatrixProjectedNumbered K B α Γ arg z f c l bs' es'' bs extraRaw
    ⟨Derivation.conjunctionLeft both⟩ right
  let out := suc (numberedTerm f c l bs extraRaw)
  have depth := (exact_OpenInstalledMatrixDispatch V H B α Γ 5 [f,c,l,bs',es''] arg z out
    (by decide) (by decide) (by decide) (by decide) source.typedArg source.typedBody).2 matrix
  exact exact_OpenZeroDepthInstance (matrixDepthAt V H) arg (numberedTerm f c l bs' es'') out depth

theorem exact_FAbsBetaOutput : FAbsBetaOutput := by
  intro V H B α Γ f ty d c l bs es bs' es' es'' arg old lifted lambda binder goal source use
  apply programCases consCode ![arg,z] goal
  intro β j Δ inserted keep single
  simp only [binaryInputsRename,zRelabel] at single
  change D B Δ (consGraph inserted (arg.relabel j) z) at single
  apply programCases append ![old.relabel j,inserted] (goal.relabel j)
  intro γ k Θ joined stay app
  let m := k ∘ j
  have scope (q : Formula α) (mem : q ∈ Γ) : q.relabel m ∈ Θ := by
    simpa only [m,formulaRelabelComposition] using stay _ (keep q mem)
  simp only [binaryInputsRename,Term.relabel_relabel] at app
  have single' : D B Θ (consGraph (inserted.relabel k) (arg.relabel m) z) := by
    simpa only [m,consGraphRename,Term.relabel_relabel,zRelabel] using renameInto single k Θ stay
  rw [formulaRelabelComposition]
  apply exact_OriginalRawRepackCases joined (goal.relabel m)
  intro δ n Ξ raw stays parsed
  let j' := n ∘ m
  have original (q : Formula α) (mem : q ∈ Γ) : q.relabel j' ∈ Ξ := by
    simpa only [j',formulaRelabelComposition] using stays _ (scope q mem)
  have finalSingle : D B Ξ (consGraph ((inserted.relabel k).relabel n) (arg.relabel j') z) := by
    simpa only [j',consGraphRename,Term.relabel_relabel,zRelabel] using renameInto single' n Ξ stays
  have finalApp : D B Ξ (appendGraph (joined.relabel n) (old.relabel j') ((inserted.relabel k).relabel n)) := by
    change D B Θ (graph2 append joined (old.relabel m) (inserted.relabel k)) at app
    have rebuilt := renameInto app n Ξ stays
    simp only [graph2Rename,Term.relabel_relabel] at rebuilt
    rw [Term.relabel_relabel]
    exact rebuilt
  have finalParse : D B Ξ (parserGraph (suc (joined.relabel n)) raw) := parsed
  have result := emit V H (f.relabel j') (ty.relabel j') (d.relabel j') (c.relabel j') (l.relabel j')
    (bs.relabel j') (es.relabel j') (bs'.relabel j') (es'.relabel j') (es''.relabel j') (arg.relabel j')
    (old.relabel j') (lifted.relabel j') (lambda.relabel j') (binder.relabel j')
    ((inserted.relabel k).relabel n) (joined.relabel n) raw (move source j' Ξ original) finalSingle finalApp finalParse
  rw [formulaRelabelComposition]
  exact use δ j' Ξ ((inserted.relabel k).relabel n) (joined.relabel n) raw original finalSingle finalApp finalParse result

#print axioms exact_FAbsBetaOutput

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsBetaOutputProofV1
