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
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphStepSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.GuardedSourceSyntaxProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalNumberedRowProofV1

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
open NumberedWindowInternalCoverNumberedLayerTargets (numberedTerm)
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
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalHeadRowsTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem numberedRename {β : Type} (h t m a b : OTerm α) (j : α → β) :
    (numberedTerm h t m a b).relabel j =
      numberedTerm (h.relabel j) (t.relabel j) (m.relabel j) (a.relabel j) (b.relabel j) := by
  change (rawCons (numeral 5) (packedBody [h,t,m,a,b])).relabel j = _
  simp only [rawConsRename,numeralRename,packedBodyRename,List.map_cons,List.map_nil] <;> rfl

private theorem atTable (F Ann AnnArgs DeclArgs : Program 1)
    (head ty mark base extras actual expected baseNeed extrasNeed need old : OTerm α)
    (table : D B Γ (programGraph (scratchTable requirementBase (requirementTableStep F Ann AnnArgs DeclArgs))
      old ![pairTerm (numeral 5) (packedBody [head,ty,mark,base,extras]),z,z]))
    (a : D B Γ (unary AnnArgs actual base))
    (d : D B Γ (unary DeclArgs expected head))
    (l : D B Γ (unary (selectedArgsRequirements F Ann AnnArgs DeclArgs) (suc baseNeed) base))
    (r : D B Γ (unary (selectedArgsRequirements F Ann AnnArgs DeclArgs) (suc extrasNeed) extras)) :
    D B Γ (unary (selectedTermRequirements F Ann AnnArgs DeclArgs)
      (suc need) (numberedTerm head ty mark base extras)) ↔
      D B Γ (eqn actual expected ⊓ lexicalJoinReport baseNeed extrasNeed need) := by
  let stage := requirementTableStep F Ann AnnArgs DeclArgs
  let fs := [head,ty,mark,base,extras]
  let p := pairTerm (numeral 5) (packedBody fs)
  let xs : Fin 4 → OTerm α := ![p,old,z,z]
  let q := numberedTerm head ty mark base extras
  let route := requirementRoute F (requirementTermRows Ann AnnArgs DeclArgs)
  let arm := numberedRequirements AnnArgs DeclArgs
  let joined : Program 4 := .composition joinRequirements ![argsRequirements (fieldAt 3),
    argsRequirements (fieldAt 4)]
  have rawRead : D B Γ (programGraph nextRaw q xs) :=
    unaryValue .succ (.projection 0) q p xs (successorValue ![p]) (projectionValue 0 xs)
  have fields := (packedNode (body := B) (Γ := Γ) (literal 1 5) (numeral 5) fs (literalGraph 5 ![q])).2
  have f0 : D B Γ (programGraph (fieldAt 0) head xs) :=
    unaryValue (field 0) nextRaw head q xs fields.1 rawRead
  have f3 : D B Γ (programGraph (fieldAt 3) base xs) :=
    unaryValue (field 3) nextRaw base q xs fields.2.2.2.1 rawRead
  have f4 : D B Γ (programGraph (fieldAt 4) extras xs) :=
    unaryValue (field 4) nextRaw extras q xs fields.2.2.2.2.1 rawRead
  have readActual : D B Γ (programGraph (after AnnArgs (fieldAt 3)) actual xs) :=
    unaryValue AnnArgs (fieldAt 3) actual base xs a f3
  have readExpected : D B Γ (programGraph (after DeclArgs (fieldAt 0)) expected xs) :=
    unaryValue DeclArgs (fieldAt 0) expected head xs d f0
  have leftBound := exact_CancellationFieldRank (B := B) (Γ := Γ) 5 base fs (by simp [fs])
  have rightBound := exact_CancellationFieldRank (B := B) (Γ := Γ) 5 extras fs (by simp [fs])
  have leftRun : D B Γ (programGraph (argsRequirements (fieldAt 3)) (suc baseNeed) xs) :=
    (exact_RawRankColumnLookup requirementBase stage (fieldAt 3) right
      B α Γ p old base (suc baseNeed) table leftBound f3).mpr l
  have rightRun : D B Γ (programGraph (argsRequirements (fieldAt 4)) (suc extrasNeed) xs) :=
    (exact_RawRankColumnLookup requirementBase stage (fieldAt 4) right
      B α Γ p old extras (suc extrasNeed) table rightBound f4).mpr r
  have positive :=
    exact_LexicalRankProjection true requirementBase route requirementArgsRow B α Γ p old (suc need) table
  have select : D B Γ (programGraph route (suc need) xs) ↔ D B Γ (programGraph arm (suc need) xs) := by
    let rows := requirementTermRows Ann AnnArgs DeclArgs
    exact exact_OpenLexicalPhysicalRoute F B α Γ 5 5 fs (rows.take 5) (rows.drop 6)
      arm p old (suc need) rfl
      (by intro e mem; simp [rows,requirementTermRows] at mem; rcases mem with h|h|h|h|h <;> cases h <;> decide)
      rawRead
  have check := exact_OpenLexicalCompare 4 (after AnnArgs (fieldAt 3)) (after DeclArgs (fieldAt 0))
    joined B α Γ xs actual expected need readActual readExpected
  refine positive.trans (select.trans (check.trans ?_))
  exact ⟨fun h => andIntro (andLeft h)
    (binaryRecover joinRequirements (argsRequirements (fieldAt 3)) (argsRequirements (fieldAt 4))
      (suc need) (suc baseNeed) (suc extrasNeed) xs (andRight h) leftRun rightRun),
    fun h => andIntro (andLeft h)
      (binaryValue joinRequirements (argsRequirements (fieldAt 3)) (argsRequirements (fieldAt 4))
        (suc need) (suc baseNeed) (suc extrasNeed) xs (andRight h) leftRun rightRun)⟩

set_option maxHeartbeats 740000 in
theorem exact_OpenLexicalNumberedRequirements : OpenLexicalNumberedRequirements := by
  intro F Ann AnnArgs DeclArgs B α Γ head ty mark base extras actual expected baseNeed extrasNeed need
    Req ReqArgs a d l r
  let p := pairTerm (numeral 5) (packedBody [head,ty,mark,base,extras])
  let R := requirementTableStep F Ann AnnArgs DeclArgs
  let src := unary Req (suc need) (numberedTerm head ty mark base extras)
  let dst := eqn actual expected ⊓ lexicalJoinReport baseNeed extrasNeed need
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
    have l' := renameInto l j Δ keep
    have r' := renameInto r j Δ keep
    simp only [unaryRename,sucRelabel] at a' d' l' r'
    apply use β j Δ keep
    simpa only [src,dst,unaryRename,numberedRename,sucRelabel,eqnRelabel,lexicalJoinReport,graph2Rename,
      ID1Completion.InternalRecursionGraphStepSyntaxProof.conjunctionRename] using
      atTable F Ann AnnArgs DeclArgs (head.relabel j) (ty.relabel j) (mark.relabel j)
        (base.relabel j) (extras.relabel j) (actual.relabel j) (expected.relabel j)
        (baseNeed.relabel j) (extrasNeed.relabel j) (need.relabel j) old table a' d' l' r'
  exact ⟨fun h => casesAt dst (fun β j Δ keep law => law.mp (renameInto h j Δ keep)),
    fun h => casesAt src (fun β j Δ keep law => law.mpr (renameInto h j Δ keep))⟩

#print axioms exact_OpenLexicalNumberedRequirements

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalNumberedRowProofV1
