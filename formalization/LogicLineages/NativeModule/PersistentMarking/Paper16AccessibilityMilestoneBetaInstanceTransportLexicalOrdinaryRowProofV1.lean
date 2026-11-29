module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalHeadRowsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRankProjectionProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalCompareOpenProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalPhysicalRouteProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationHeadsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackRawRankProjectionProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypedMemoChildClosedProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenNodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationStepPeelSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphStepSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.GuardedSourceSyntaxProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalOrdinaryRowProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalApplicationCertificateConstructorsSupportProof (unaryValue)
open ID1Completion.InternalApplicationStepPeelSupportProof (andIntro andLeft andRight)
open ID1Completion.InternalControlGraphSupportProof (projectionValue successorValue)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel sucRelabel zRelabel)
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open ID1Completion.InternalUnpair (right)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (z suc rawCons unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody packedBodyRename rawConsRename unaryRename)
open NumberedWindowInternalSparsePathEnvelopeOpenNodeProof (packedNode)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparseFieldParser (nextRaw scratchTable)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalSparsePathEnvelope (field)
open NumberedWindowInternalCoverSelectedGrammarOrdinaryOwnTargets (ordinaryKey)
open NumberedWindowInternalLiteralTypedMemoChildClosedProof (typedPairRename)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open Paper16AccessibilityMilestoneStructuralStackRawRankProjectionProofV1 (exact_RawRankColumnLookup)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationHeadsProofV1 (exact_CancellationFieldRank)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRawRequirementsTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRankProjectionProofV1 (exact_LexicalRankProjection)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalCompareOpenProofV1 (exact_OpenLexicalCompare)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalPhysicalRouteProofV1 (exact_OpenLexicalPhysicalRoute)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalHeadRowsTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem ordinaryRename {β : Type} (h a : OTerm α) (j : α → β) :
    (ordinaryKey h a).relabel j = ordinaryKey (h.relabel j) (a.relabel j) := by
  change (rawCons (numeral 4) (packedBody [h,a])).relabel j = _
  simp only [rawConsRename,numeralRename,packedBodyRename,List.map_cons,List.map_nil] <;> rfl

private theorem atTable (F Ann AnnArgs DeclArgs : Program 1)
    (head args actual expected need old : OTerm α)
    (table : D B Γ (programGraph (scratchTable requirementBase (requirementTableStep F Ann AnnArgs DeclArgs))
      old ![pairTerm (numeral 4) (packedBody [head,args]),z,z]))
    (a : D B Γ (unary AnnArgs actual args))
    (d : D B Γ (unary DeclArgs expected head)) :
    D B Γ (unary (selectedTermRequirements F Ann AnnArgs DeclArgs) (suc need) (ordinaryKey head args)) ↔
      D B Γ (eqn actual expected ⊓ unary (selectedArgsRequirements F Ann AnnArgs DeclArgs) (suc need) args) := by
  let stage := requirementTableStep F Ann AnnArgs DeclArgs
  let p := pairTerm (numeral 4) (packedBody [head,args])
  let xs : Fin 4 → OTerm α := ![p,old,z,z]
  let q := ordinaryKey head args
  let route := requirementRoute F (requirementTermRows Ann AnnArgs DeclArgs)
  let arm := ordinaryRequirements AnnArgs DeclArgs
  have rawRead : D B Γ (programGraph nextRaw q xs) :=
    unaryValue .succ (.projection 0) q p xs (successorValue ![p]) (projectionValue 0 xs)
  have fields := (packedNode (body := B) (Γ := Γ) (literal 1 4) (numeral 4)
    [head,args] (literalGraph 4 ![q])).2
  have f0 : D B Γ (programGraph (fieldAt 0) head xs) :=
    unaryValue (field 0) nextRaw head q xs fields.1 rawRead
  have f1 : D B Γ (programGraph (fieldAt 1) args xs) :=
    unaryValue (field 1) nextRaw args q xs fields.2.1 rawRead
  have readsA : D B Γ (programGraph (after AnnArgs (fieldAt 1)) actual xs) :=
    unaryValue AnnArgs (fieldAt 1) actual args xs a f1
  have readsD : D B Γ (programGraph (after DeclArgs (fieldAt 0)) expected xs) :=
    unaryValue DeclArgs (fieldAt 0) expected head xs d f0
  have bound := exact_CancellationFieldRank (B := B) (Γ := Γ) 4 args [head,args] (by simp)
  have other := exact_RawRankColumnLookup requirementBase stage (fieldAt 1) right
    B α Γ p old args (suc need) table bound f1
  have positive :=
    exact_LexicalRankProjection true requirementBase route requirementArgsRow B α Γ p old (suc need) table
  have select : D B Γ (programGraph route (suc need) xs) ↔ D B Γ (programGraph arm (suc need) xs) := by
    let rows := requirementTermRows Ann AnnArgs DeclArgs
    exact exact_OpenLexicalPhysicalRoute F B α Γ 4 2 [head,args] (rows.take 4) (rows.drop 5)
      arm p old (suc need) rfl (by intro e mem; simp [rows,requirementTermRows] at mem; rcases mem with h|h|h|h <;> cases h <;> decide)
      rawRead
  have checked := exact_OpenLexicalCompare 4 (after AnnArgs (fieldAt 1)) (after DeclArgs (fieldAt 0))
    (argsRequirements (fieldAt 1)) B α Γ xs actual expected need readsA readsD
  refine positive.trans (select.trans (checked.trans ?_))
  exact ⟨fun h => andIntro (andLeft h) (other.mp (andRight h)),
    fun h => andIntro (andLeft h) (other.mpr (andRight h))⟩

set_option maxHeartbeats 720000 in
theorem exact_OpenLexicalOrdinaryRequirements : OpenLexicalOrdinaryRequirements := by
  intro F Ann AnnArgs DeclArgs B α Γ head args actual expected need Req ReqArgs a d
  let p := pairTerm (numeral 4) (packedBody [head,args])
  let R := requirementTableStep F Ann AnnArgs DeclArgs
  let src := unary Req (suc need) (ordinaryKey head args)
  let dst := eqn actual expected ⊓ unary ReqArgs (suc need) args
  have casesAt (goal : Formula α)
      (use : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)),
        (∀ f ∈ Γ, f.relabel j ∈ Δ) →
        (D B Δ (src.relabel j) ↔ D B Δ (dst.relabel j)) →
        D B Δ (goal.relabel j)) : D B Γ goal := by
    apply programCases (scratchTable requirementBase R) ![p,z,z] goal
    intro β j Δ old keep table
    simp only [p,typedPairRename,packedBodyRename,numeralRename,tripleInputsRename,zRelabel] at table
    have a' := renameInto a j Δ keep
    have d' := renameInto d j Δ keep
    simp only [unaryRename] at a' d'
    apply use β j Δ keep
    simpa only [src,dst,unaryRename,ordinaryRename,sucRelabel,eqnRelabel,
      ID1Completion.InternalRecursionGraphStepSyntaxProof.conjunctionRename] using
      atTable F Ann AnnArgs DeclArgs (head.relabel j) (args.relabel j) (actual.relabel j)
        (expected.relabel j) (need.relabel j) old table a' d'
  exact ⟨fun h => casesAt dst (fun β j Δ keep law => law.mp (renameInto h j Δ keep)),
    fun h => casesAt src (fun β j Δ keep law => law.mpr (renameInto h j Δ keep))⟩

#print axioms exact_OpenLexicalOrdinaryRequirements

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalOrdinaryRowProofV1
