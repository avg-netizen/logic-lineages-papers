module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalLambdaRowTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRankProjectionProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackRawRankProjectionProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationHeadsProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenRowsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypedMemoChildClosedProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenNodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedGrammarLambdaOwnTermPartProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceNormalizationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphValueProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.GuardedSourceSyntaxProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalLambdaRowProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptance (branch)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalAcceptanceBranchProof
  (zeroBranchIntro zeroBranchElim successorBranchIntro successorBranchElim)
open ID1Completion.InternalAcceptanceNormalizationProof (normalizeValue normalizeAccept)
open ID1Completion.InternalApplicationCertificateConstructorsSupportProof (unaryValue binaryRecover binaryValue)
open ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof (graph2Rename)
open ID1Completion.InternalControlGraphSupportProof (programRename successorValue projectionValue)
open ID1Completion.InternalControlGraphValueProof (equalsOneZeroValue)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (symm sucNeZeroApply)
open ID1Completion.InternalUnpair (left)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open LogicLineages.ComputabilityKnowledge.GorbowVerifierNormalization (normalize)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelope (field)
open NumberedWindowInternalSparsePathEnvelopeTargets (z suc unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody packedBodyRename unaryRename)
open NumberedWindowInternalSparsePathEnvelopeOpenNodeProof (packedNode)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparseFieldParser (scratchTable atRaw nextRaw)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalCoverSelectedGrammarLambdaOwnTermPartProof (lambdaRename)
open NumberedWindowInternalLiteralTypedMemoChildClosedProof (typedPairRename)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (exact_OpenLiteralOtherTag)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open Paper16AccessibilityMilestoneStructuralStackRawRankProjectionProofV1 (exact_RawRankColumnLookup)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationHeadsProofV1
  (exact_CancellationFieldRank)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRawRequirementsTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRankProjectionProofV1 (exact_LexicalRankProjection)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalLambdaRowTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private def lambdaArm : Program 4 :=
  .composition dischargeRequirements ![termRequirements (fieldAt 1),fieldAt 0]

private theorem off (tag : Nat) (p : tag ≠ 2) (dom child old : OTerm α) :
    let raw := lambdaTerm dom child
    let prior := pairTerm (numeral 2) (packedBody [dom,child])
    D B Γ (programGraph (normalize (atRaw (header tag 2))) z ![prior,old,z,z]) := by
  intro raw prior
  let tape : Fin 4 → OTerm α := ![prior,old,z,z]
  have rawAt : D B Γ (programGraph nextRaw raw tape) :=
    unaryValue .succ (.projection 0) raw prior tape (successorValue ![prior]) (projectionValue 0 tape)
  have offTag : D B Γ (unary (header tag 2) z raw) :=
    exact_OpenLiteralOtherTag tag 2 2 [dom,child] (fun e => p e.symm)
  have dead := unaryValue (header tag 2) nextRaw z raw tape offTag rawAt
  exact normalizeValue (atRaw (header tag 2)) z z tape equalsOneZeroValue dead

private theorem routeLambda (F Ann AnnArgs DeclArgs : Program 1) (dom child old out : OTerm α) :
    let prior := pairTerm (numeral 2) (packedBody [dom,child])
    let tape : Fin 4 → OTerm α := ![prior,old,z,z]
    D B Γ (programGraph (requirementRoute F (requirementTermRows Ann AnnArgs DeclArgs)) out tape) ↔
    D B Γ (programGraph lambdaArm out tape) := by
  intro prior tape
  let raw := lambdaTerm dom child
  let pass := normalize (atRaw (header 2 2))
  have rawAt : D B Γ (programGraph nextRaw raw tape) :=
    unaryValue .succ (.projection 0) raw prior tape (successorValue ![prior]) (projectionValue 0 tape)
  have values := packedNode (body := B) (Γ := Γ) (literal 1 2) (numeral 2) [dom,child] (literalGraph 2 ![raw])
  have current : D B Γ (programGraph pass (suc z) tape) :=
    normalizeAccept (atRaw (header 2 2)) tape
      (unaryValue (header 2 2) nextRaw (suc z) raw tape values.1 rawAt)
  let tail := requirementRoute F ([(3,1,ID1Completion.InternalLessThan.constantOne 4),
    (4,2,ordinaryRequirements AnnArgs DeclArgs),(5,5,numberedRequirements AnnArgs DeclArgs),
    (6,4,auxiliaryRequirements Ann)] : List (Nat × Nat × Program 4))
  let hit := branch pass tail lambdaArm
  let skip1 := branch (normalize (atRaw (header 1 2))) hit
    (.composition singletonRequirement ![fieldAt 1,fieldAt 0])
  have first := off (B := B) (Γ := Γ) 0 (by decide) dom child old
  have second := off (B := B) (Γ := Γ) 1 (by decide) dom child old
  change (D B Γ (programGraph
    (branch (normalize (atRaw (header 0 2))) skip1 (ID1Completion.InternalLessThan.constantOne 4)) out tape) ↔ _)
  constructor
  · intro report
    have at1 := zeroBranchElim _ _ _ out tape first report
    have at2 := zeroBranchElim _ _ _ out tape second at1
    exact successorBranchElim pass tail lambdaArm out z tape current at2
  · intro report
    exact zeroBranchIntro _ _ _ out tape first (zeroBranchIntro _ _ _ out tape second
      (successorBranchIntro pass tail lambdaArm out z tape current report))

private theorem atKnownTable (F Ann AnnArgs DeclArgs : Program 1)
    (dom child old childOutput parentOutput : OTerm α)
    (tab : D B Γ (programGraph (scratchTable requirementBase (requirementTableStep F Ann AnnArgs DeclArgs))
      old ![pairTerm (numeral 2) (packedBody [dom,child]),z,z]))
    (seen : D B Γ (unary (selectedTermRequirements F Ann AnnArgs DeclArgs) childOutput child)) :
    D B Γ (unary (selectedTermRequirements F Ann AnnArgs DeclArgs) parentOutput (lambdaTerm dom child)) ↔
      D B Γ (lexicalLambdaRow parentOutput childOutput dom) := by
  let p := pairTerm (numeral 2) (packedBody [dom,child])
  let xs : Fin 4 → OTerm α := ![p,old,z,z]
  let raw := lambdaTerm dom child
  let stage := requirementTableStep F Ann AnnArgs DeclArgs
  let route := requirementRoute F (requirementTermRows Ann AnnArgs DeclArgs)
  have key : D B Γ (programGraph nextRaw raw xs) :=
    unaryValue .succ (.projection 0) raw p xs (successorValue ![p]) (projectionValue 0 xs)
  have fields := (packedNode (body := B) (Γ := Γ) (literal 1 2) (numeral 2) [dom,child] (literalGraph 2 ![raw])).2
  have f0 : D B Γ (programGraph (fieldAt 0) dom xs) :=
    unaryValue (field 0) nextRaw dom raw xs fields.1 key
  have f1 : D B Γ (programGraph (fieldAt 1) child xs) :=
    unaryValue (field 1) nextRaw child raw xs fields.2.1 key
  have rank := exact_CancellationFieldRank (B := B) (Γ := Γ) 2 child [dom,child] (by simp)
  have oldChild : D B Γ (programGraph (termRequirements (fieldAt 1)) childOutput xs) :=
    (exact_RawRankColumnLookup requirementBase stage (fieldAt 1) left
      B α Γ p old child childOutput tab rank f1).mpr seen
  have step :
      (D B Γ (unary (selectedTermRequirements F Ann AnnArgs DeclArgs) parentOutput raw) ↔
        D B Γ (programGraph route parentOutput xs)) :=
    exact_LexicalRankProjection true requirementBase route requirementArgsRow B α Γ p old parentOutput tab
  refine step.trans ((routeLambda F Ann AnnArgs DeclArgs dom child old parentOutput).trans ?_)
  exact ⟨fun h => binaryRecover dischargeRequirements (termRequirements (fieldAt 1)) (fieldAt 0)
    parentOutput childOutput dom xs h oldChild f0,
    fun h => binaryValue dischargeRequirements (termRequirements (fieldAt 1)) (fieldAt 0)
      parentOutput childOutput dom xs h oldChild f0⟩

set_option maxHeartbeats 680000 in
theorem exact_OpenLexicalLambdaRequirementRow : OpenLexicalLambdaRequirementRow := by
  intro F Ann AnnArgs DeclArgs B α Γ dom child childOutput parentOutput Req childRun
  let p := pairTerm (numeral 2) (packedBody [dom,child])
  let stage := requirementTableStep F Ann AnnArgs DeclArgs
  let src := unary Req parentOutput (lambdaTerm dom child)
  let dst := lexicalLambdaRow parentOutput childOutput dom
  have casesAtTable (goal : Formula α)
      (consume : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)),
        (∀ f ∈ Γ, f.relabel j ∈ Δ) →
        (D B Δ (src.relabel j) ↔ D B Δ (dst.relabel j)) →
        D B Δ (goal.relabel j)) : D B Γ goal := by
    apply programCases (scratchTable requirementBase stage) ![p,z,z] goal
    intro β j Δ old keep tab
    have renamed := renameInto childRun j Δ keep
    simp only [unaryRename] at renamed
    simp only [tripleInputsRename,zRelabel,p,typedPairRename,packedBodyRename,
      ID1Completion.GuardedSourceSyntaxProof.numeralRename] at tab
    apply consume β j Δ keep
    simpa only [src,dst,lexicalLambdaRow,unaryRename,lambdaRename,graph2Rename] using
      atKnownTable F Ann AnnArgs DeclArgs (dom.relabel j) (child.relabel j)
        old (childOutput.relabel j) (parentOutput.relabel j) tab renamed
  exact ⟨fun h => casesAtTable dst (fun β j Δ keep linear =>
      linear.mp (renameInto h j Δ keep)),
    fun h => casesAtTable src (fun β j Δ keep linear =>
      linear.mpr (renameInto h j Δ keep))⟩

#print axioms exact_OpenLexicalLambdaRequirementRow

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalLambdaRowProofV1
