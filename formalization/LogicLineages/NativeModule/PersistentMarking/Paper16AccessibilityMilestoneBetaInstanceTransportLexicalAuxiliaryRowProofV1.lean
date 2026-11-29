module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalAuxiliaryRowTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRankProjectionProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalCompareOpenProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalPhysicalRouteProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationHeadsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackRawRankProjectionProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypedMemoChildClosedProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeMemoOpenStepCodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairGraphProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenNodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationStepPeelSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphStepSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.GuardedSourceSyntaxProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalAuxiliaryRowProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalApplicationCertificateConstructorsSupportProof (unaryValue binaryRecover binaryValue)
open ID1Completion.InternalApplicationStepPeelSupportProof (andIntro andLeft andRight)
open ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof (graph2Rename)
open ID1Completion.InternalControlGraphSupportProof (projectionValue successorValue)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel sucRelabel zRelabel)
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open ID1Completion.InternalUnpair (left)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (z suc rawCons unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody packedBodyRename rawConsRename unaryRename)
open NumberedWindowInternalSparsePathEnvelopeOpenNodeProof (packedNode)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparseFieldParser (nextRaw scratchTable)
open NumberedWindowInternalSparsePair (pairTerm fieldCons)
open NumberedWindowInternalSparsePairGraphProof (consGraph)
open NumberedWindowInternalAuxExchangeMemoOpenStepCodeProof (binaryGraph)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalSparsePathEnvelope (field)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open NumberedWindowInternalLiteralTypedMemoChildClosedProof (typedPairRename)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open Paper16AccessibilityMilestoneStructuralStackRawRankProjectionProofV1 (exact_RawRankColumnLookup)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationHeadsProofV1 (exact_CancellationFieldRank)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRawRequirementsTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRankProjectionProofV1 (exact_LexicalRankProjection)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalCompareOpenProofV1 (exact_OpenLexicalCompare)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalPhysicalRouteProofV1 (exact_OpenLexicalPhysicalRoute)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalJoinReportTargetsV1 (lexicalJoinReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalAuxiliaryRowTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem auxRename {β : Type} (d c f a : OTerm α) (j : α → β) :
    (auxiliaryTerm d c f a).relabel j =
      auxiliaryTerm (d.relabel j) (c.relabel j) (f.relabel j) (a.relabel j) := by
  change (rawCons (numeral 6) (packedBody [d,c,f,a])).relabel j = _
  simp only [rawConsRename,numeralRename,packedBodyRename,List.map_cons,List.map_nil] <;> rfl

private theorem atTable (F Ann AnnArgs DeclArgs : Program 1)
    (dom cod fn arg fnNeed argNeed need old : OTerm α)
    (table : D B Γ (programGraph (scratchTable requirementBase (requirementTableStep F Ann AnnArgs DeclArgs))
      old ![pairTerm (numeral 6) (packedBody [dom,cod,fn,arg]),z,z]))
    (fa : D B Γ (unary Ann (rawCons dom cod) fn))
    (aa : D B Γ (unary Ann dom arg))
    (fr : D B Γ (unary (selectedTermRequirements F Ann AnnArgs DeclArgs) (suc fnNeed) fn))
    (ar : D B Γ (unary (selectedTermRequirements F Ann AnnArgs DeclArgs) (suc argNeed) arg)) :
    D B Γ (unary (selectedTermRequirements F Ann AnnArgs DeclArgs) (suc need)
      (auxiliaryTerm dom cod fn arg)) ↔
      D B Γ (lexicalJoinReport fnNeed argNeed need) := by
  let stage := requirementTableStep F Ann AnnArgs DeclArgs
  let fs := [dom,cod,fn,arg]
  let p := pairTerm (numeral 6) (packedBody fs)
  let xs : Fin 4 → OTerm α := ![p,old,z,z]
  let q := auxiliaryTerm dom cod fn arg
  let route := requirementRoute F (requirementTermRows Ann AnnArgs DeclArgs)
  let arm := auxiliaryRequirements Ann
  let testFn := eqRequirements (after Ann (fieldAt 2)) (consOf (fieldAt 0) (fieldAt 1))
  let testArg := eqRequirements (after Ann (fieldAt 3)) (fieldAt 0)
  let branchFn := requireFlag testFn (termRequirements (fieldAt 2))
  let branchArg := requireFlag testArg (termRequirements (fieldAt 3))
  have rawRead : D B Γ (programGraph nextRaw q xs) :=
    unaryValue .succ (.projection 0) q p xs (successorValue ![p]) (projectionValue 0 xs)
  have fields := (packedNode (body := B) (Γ := Γ) (literal 1 6) (numeral 6) fs (literalGraph 6 ![q])).2
  have f0 : D B Γ (programGraph (fieldAt 0) dom xs) :=
    unaryValue (field 0) nextRaw dom q xs fields.1 rawRead
  have f1 : D B Γ (programGraph (fieldAt 1) cod xs) :=
    unaryValue (field 1) nextRaw cod q xs fields.2.1 rawRead
  have f2 : D B Γ (programGraph (fieldAt 2) fn xs) :=
    unaryValue (field 2) nextRaw fn q xs fields.2.2.1 rawRead
  have f3 : D B Γ (programGraph (fieldAt 3) arg xs) :=
    unaryValue (field 3) nextRaw arg q xs fields.2.2.2.1 rawRead
  have actualFn : D B Γ (programGraph (after Ann (fieldAt 2)) (rawCons dom cod) xs) :=
    unaryValue Ann (fieldAt 2) (rawCons dom cod) fn xs fa f2
  have actualArg : D B Γ (programGraph (after Ann (fieldAt 3)) dom xs) :=
    unaryValue Ann (fieldAt 3) dom arg xs aa f3
  have arrowType : D B Γ (programGraph (consOf (fieldAt 0) (fieldAt 1)) (rawCons dom cod) xs) :=
    binaryGraph fieldCons (fieldAt 0) (fieldAt 1) (rawCons dom cod) dom cod xs
      (consGraph dom cod) f0 f1
  have fnRank := exact_CancellationFieldRank (B := B) (Γ := Γ) 6 fn fs (by simp [fs])
  have argRank := exact_CancellationFieldRank (B := B) (Γ := Γ) 6 arg fs (by simp [fs])
  have fnSource := (exact_RawRankColumnLookup requirementBase stage (fieldAt 2) left
      B α Γ p old fn (suc fnNeed) table fnRank f2).mpr fr
  have argSource := (exact_RawRankColumnLookup requirementBase stage (fieldAt 3) left
      B α Γ p old arg (suc argNeed) table argRank f3).mpr ar
  have joinedFn : D B Γ (programGraph branchFn (suc fnNeed) xs) :=
    (exact_OpenLexicalCompare 4 (after Ann (fieldAt 2)) (consOf (fieldAt 0) (fieldAt 1))
      (termRequirements (fieldAt 2)) B α Γ xs (rawCons dom cod) (rawCons dom cod)
      fnNeed actualFn arrowType).mpr (andIntro ⟨refl _⟩ fnSource)
  have joinedArg : D B Γ (programGraph branchArg (suc argNeed) xs) :=
    (exact_OpenLexicalCompare 4 (after Ann (fieldAt 3)) (fieldAt 0) (termRequirements (fieldAt 3))
      B α Γ xs dom dom argNeed actualArg f0).mpr (andIntro ⟨refl _⟩ argSource)
  have positive :=
    exact_LexicalRankProjection true requirementBase route requirementArgsRow B α Γ p old (suc need) table
  have select : D B Γ (programGraph route (suc need) xs) ↔ D B Γ (programGraph arm (suc need) xs) := by
    let rows := requirementTermRows Ann AnnArgs DeclArgs
    exact exact_OpenLexicalPhysicalRoute F B α Γ 6 4 fs (rows.take 6) (rows.drop 7)
      arm p old (suc need) rfl
      (by intro e mem; simp [rows,requirementTermRows] at mem; rcases mem with h|h|h|h|h|h <;> cases h <;> simp)
      rawRead
  refine positive.trans (select.trans ?_)
  exact ⟨fun h => binaryRecover joinRequirements branchFn branchArg
      (suc need) (suc fnNeed) (suc argNeed) xs h joinedFn joinedArg,
    fun h => binaryValue joinRequirements branchFn branchArg
      (suc need) (suc fnNeed) (suc argNeed) xs h joinedFn joinedArg⟩

set_option maxHeartbeats 750000 in
theorem exact_OpenLexicalAuxiliaryRequirements : OpenLexicalAuxiliaryRequirements := by
  intro F Ann AnnArgs DeclArgs B α Γ dom cod fn arg fnNeed argNeed need Req fa aa fr ar
  let p := pairTerm (numeral 6) (packedBody [dom,cod,fn,arg])
  let R := requirementTableStep F Ann AnnArgs DeclArgs
  let src := unary Req (suc need) (auxiliaryTerm dom cod fn arg)
  let dst := lexicalJoinReport fnNeed argNeed need
  have casesAt (goal : Formula α)
      (use : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)),
        (∀ f ∈ Γ, f.relabel j ∈ Δ) →
        (D B Δ (src.relabel j) ↔ D B Δ (dst.relabel j)) →
        D B Δ (goal.relabel j)) : D B Γ goal := by
    apply programCases (scratchTable requirementBase R) ![p,z,z] goal
    intro β j Δ old keep table
    simp only [p,typedPairRename,packedBodyRename,numeralRename,tripleInputsRename,zRelabel] at table
    have fa' := renameInto fa j Δ keep
    have aa' := renameInto aa j Δ keep
    have fr' := renameInto fr j Δ keep
    have ar' := renameInto ar j Δ keep
    simp only [unaryRename,sucRelabel,rawConsRename] at fa' aa' fr' ar'
    apply use β j Δ keep
    simpa only [src,dst,unaryRename,auxRename,sucRelabel,lexicalJoinReport,graph2Rename] using
      atTable F Ann AnnArgs DeclArgs (dom.relabel j) (cod.relabel j) (fn.relabel j) (arg.relabel j)
        (fnNeed.relabel j) (argNeed.relabel j) (need.relabel j) old table fa' aa' fr' ar'
  exact ⟨fun h => casesAt dst (fun β j Δ keep law => law.mp (renameInto h j Δ keep)),
    fun h => casesAt src (fun β j Δ keep law => law.mpr (renameInto h j Δ keep))⟩

#print axioms exact_OpenLexicalAuxiliaryRequirements

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalAuxiliaryRowProofV1
