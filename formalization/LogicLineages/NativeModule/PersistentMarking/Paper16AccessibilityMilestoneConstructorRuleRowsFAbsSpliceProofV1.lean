module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsSpliceTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixScratchParserProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixStageBoundProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsMapAppendProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalFunctionalRawRepackInverseProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestPredecessorProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsSpliceProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchIntro successorBranchIntro)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalApplicationCertificateConstructors (graph3)
open ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof (graph2Rename graph3Rename)
open ID1Completion.InternalApplicationValidityStackAppend (append)
open ID1Completion.InternalControlGraphSupportProof
  (compositionValue projectionValue successorValue valueUnique headTransport outputTransport)
open ID1Completion.InternalEqualityTest (predecessor equalityTest)
open ID1Completion.InternalEqualityTestCompositionProof (equalityOfEqual)
open ID1Completion.InternalEqualityTestPredecessorProof (predecessorSuccessor)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalLessThan (ltTest)
open ID1Completion.InternalLessThanSupportProof (rejectOfEqual)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open ID1Completion.InternalTagArithmeticSyntaxProof (zRelabel sucRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFunctionalRawRepack (repack)
open NumberedWindowInternalFunctionalRawRepackInverseProof (exact_FunctionalRawRepackOfParser)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralSingletonAtomsNumericProof (retainSingleton)
open NumberedWindowInternalLiteralSingletonBoundMachineProof
open NumberedWindowInternalLiteralSingletonBoundOpenEvaluationProof (readBoundComparison)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (boundTerm)
open NumberedWindowInternalScratchAppendOpenTargets (appendGraph)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (parserRename tripleInputsRename)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEmptyArgsTargetsV1 (matrixArgumentValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixScratchParserProofV2 (exact_MatrixScratchParser)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixScratchParserTargetsV2 (matrixScratchEntry)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixStageBoundProofV1 (exact_MatrixValueAtBound)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapProofV1 (exact_OpenScratchMapNil exact_OpenScratchMapCons)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapTargetsV1 (scratchMap)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1 (singletonMatrixValue)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsMapAppendProofV1 (exact_OpenScratchMapAppend)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsSpliceTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem directBound (H : Program 2) (arg dom : OTerm α) :
    D B Γ (programGraph (boundInstance H) (suc arg) ![arg,z,boundTerm dom z]) := by
  let xs : Fin 3 → OTerm α := ![arg,z,boundTerm dom z]
  have before : D B Γ (programGraph boundBeforeDepth z xs) :=
    readBoundComparison ltTest arg z dom z z (rejectOfEqual z z ⟨refl z⟩)
  have hit : D B Γ (programGraph boundAtDepth (suc z) xs) :=
    readBoundComparison equalityTest arg z dom z (suc z) (equalityOfEqual z z ⟨refl z⟩)
  have direct : D B Γ (programGraph directInsertion (suc arg) xs) := by
    apply compositionValue .succ (fun _ : Fin 1 => .projection 0) (suc arg) xs ![arg]
      (successorValue ![arg])
    intro k
    obtain rfl := Fin.eq_zero k
    exact projectionValue 0 xs
  have shifted := zeroBranchIntro (.projection 1) directInsertion (.composition H ![.projection 0,.projection 1])
    (suc arg) xs (projectionValue 1 xs) direct
  have equalCase := successorBranchIntro boundAtDepth boundLowered (shiftedInsertion H) (suc arg) z xs hit shifted
  exact zeroBranchIntro boundBeforeDepth (branch boundAtDepth boundLowered (shiftedInsertion H))
    retainSingleton (suc arg) xs before equalCase

theorem exact_FAbsBinderSplice : FAbsBinderSplice := by
  intro H B α Γ arg dom binder inserted old added
  let K := boundInstance H
  let F := matrixScratchEntry K
  let M := singletonMatrixValue K
  let head := boundTerm dom z
  let tape : Fin 3 → OTerm α := ![arg,z,head]
  have matrix : D B Γ (programGraph M (suc arg) tape) :=
    exact_MatrixValueAtBound K B α Γ arg z dom z arg (directBound H arg dom)
  have mapped : D B Γ (programGraph F arg tape) := by
    apply compositionValue predecessor (fun _ : Fin 1 => M) arg tape ![suc arg] (predecessorSuccessor arg)
    intro i
    obtain rfl := Fin.eq_zero i
    exact matrix
  exact exact_OpenScratchMapCons F B α Γ binder arg z head z arg z inserted old mapped
    (exact_OpenScratchMapNil F B α Γ arg z) added

private theorem recoverAppendImage (K : Program 3)
    (arg oldRaw liftedRaw lambdaRaw outRaw old lifted lambda out binder inserted candidate : OTerm α)
    (oldParsed : D B Γ (parserGraph (suc old) oldRaw))
    (liftedParsed : D B Γ (parserGraph (suc lifted) liftedRaw))
    (lambdaParsed : D B Γ (parserGraph (suc lambda) lambdaRaw))
    (outParsed : D B Γ (parserGraph (suc out) outRaw))
    (splice : D B Γ (graph3 (scratchMap (matrixScratchEntry K)) inserted binder arg z))
    (bodyAppend : D B Γ (appendGraph lambda lifted binder))
    (targetAppend : D B Γ (appendGraph out old inserted))
    (cancelled : D B Γ (graph3 (matrixArgumentValue K) oldRaw arg z liftedRaw))
    (observed : D B Γ (graph3 (matrixArgumentValue K) candidate arg z lambdaRaw)) :
    D B Γ (graph3 (matrixArgumentValue K) outRaw arg z lambdaRaw) := by
  let P := matrixArgumentValue K
  let F := matrixScratchEntry K
  obtain ⟨p⟩ := liftedParsed
  obtain ⟨q⟩ := cancelled
  have oldMap := (exact_MatrixScratchParser K B α Γ liftedRaw arg z lifted oldRaw old
    ⟨Derivation.conjunctionIntroduction p q⟩).2 oldParsed
  apply programCases (scratchMap F) ![lambda,arg,z] (graph3 P outRaw arg z lambdaRaw)
  intro β j Δ actual stay reported
  have actualMap : D B Δ (graph3 (scratchMap F) actual (lambda.relabel j) (arg.relabel j) z) := by
    change D B Δ (programGraph (scratchMap F) actual ![lambda.relabel j,arg.relabel j,z])
    simpa only [tripleInputsRename,zRelabel] using reported
  have oldMap' := renameInto oldMap j Δ stay
  have splice' := renameInto splice j Δ stay
  have observed' := renameInto observed j Δ stay
  simp only [graph3Rename,zRelabel] at oldMap' splice' observed'
  have join := renameInto bodyAppend j Δ stay
  have expected := renameInto targetAppend j Δ stay
  change D B Δ ((ID1Completion.InternalApplicationCertificateConstructors.graph2 append lambda lifted binder).relabel j) at join
  change D B Δ ((ID1Completion.InternalApplicationCertificateConstructors.graph2 append out old inserted).relabel j) at expected
  simp only [graph2Rename] at join expected
  have actualAppend := exact_OpenScratchMapAppend F B β Δ (lifted.relabel j) (binder.relabel j)
    (arg.relabel j) z (inserted.relabel j) (lambda.relabel j) (old.relabel j) actual splice' join oldMap' actualMap
  have sameScratch := valueUnique append actual (out.relabel j) ![old.relabel j,inserted.relabel j] actualAppend expected
  have lambdaParsed' := renameInto lambdaParsed j Δ stay
  have outParsed' := renameInto outParsed j Δ stay
  simp only [parserRename,sucRelabel] at lambdaParsed' outParsed'
  have actualParse := (exact_MatrixScratchParser K B β Δ (lambdaRaw.relabel j) (arg.relabel j) z
    (lambda.relabel j) (candidate.relabel j) actual
    (by
      obtain ⟨p⟩ := lambdaParsed'
      obtain ⟨q⟩ := observed'
      exact ⟨Derivation.conjunctionIntroduction p q⟩)).1 actualMap
  have actualRepack := exact_FunctionalRawRepackOfParser (candidate.relabel j) actual actualParse
  have sameRepack := headTransport repack (candidate.relabel j) actual (out.relabel j) Fin.elim0 sameScratch actualRepack
  have expectedRepack := exact_FunctionalRawRepackOfParser (outRaw.relabel j) (out.relabel j) outParsed'
  have sameRaw := valueUnique repack (candidate.relabel j) (outRaw.relabel j) ![out.relabel j] sameRepack expectedRepack
  rw [graph3Rename,zRelabel]
  exact outputTransport P (candidate.relabel j) (outRaw.relabel j) ![arg.relabel j,z,lambdaRaw.relabel j] sameRaw observed'

theorem exact_FAbsExtraSplice : FAbsExtraSplice := by
  intro H B α Γ arg dom oldRaw liftedRaw lambdaRaw outRaw old lifted lambda out binder inserted
    oldParsed liftedParsed lambdaParsed outParsed oldCell newCell bodyAppend targetAppend cancelled
  let K := boundInstance H
  let P := matrixArgumentValue K
  have splice := exact_FAbsBinderSplice H B α Γ arg dom binder inserted oldCell newCell
  apply programCases P ![arg,z,lambdaRaw] (graph3 P outRaw arg z lambdaRaw)
  intro β j Δ candidate stay observed
  have oldRead := renameInto oldParsed j Δ stay
  have liftRead := renameInto liftedParsed j Δ stay
  have lamRead := renameInto lambdaParsed j Δ stay
  have outRead := renameInto outParsed j Δ stay
  simp only [parserRename,sucRelabel] at oldRead liftRead lamRead outRead
  have mapped := renameInto splice j Δ stay
  have cancel := renameInto cancelled j Δ stay
  simp only [graph3Rename,zRelabel] at mapped cancel ⊢
  have join := renameInto bodyAppend j Δ stay
  have endJoin := renameInto targetAppend j Δ stay
  change D B Δ ((ID1Completion.InternalApplicationCertificateConstructors.graph2 append lambda lifted binder).relabel j) at join
  change D B Δ ((ID1Completion.InternalApplicationCertificateConstructors.graph2 append out old inserted).relabel j) at endJoin
  simp only [graph2Rename] at join endJoin
  simp only [tripleInputsRename,zRelabel] at observed
  exact recoverAppendImage K (arg.relabel j) (oldRaw.relabel j) (liftedRaw.relabel j)
    (lambdaRaw.relabel j) (outRaw.relabel j) (old.relabel j) (lifted.relabel j) (lambda.relabel j)
    (out.relabel j) (binder.relabel j) (inserted.relabel j) candidate oldRead liftRead lamRead
    outRead mapped join endJoin cancel observed

#print axioms exact_FAbsBinderSplice
#print axioms exact_FAbsExtraSplice

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsSpliceProofV1
