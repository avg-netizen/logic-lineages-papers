module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalArgsConsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRankProjectionProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackRawRankProjectionProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenCellProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypedMemoChildClosedProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeKeyChecks
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalArgsConsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceBranchProof (successorBranchIntro successorBranchElim)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalApplicationCertificateConstructors (graph2)
open ID1Completion.InternalApplicationCertificateConstructorsSupportProof (unaryValue binaryRecover binaryValue)
open ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof (graph2Rename)
open ID1Completion.InternalControlGraphSupportProof (projectionValue successorValue)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (zRelabel)
open ID1Completion.InternalUnpair (left right)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldCell (cellGood cellHead cellTail)
open NumberedWindowInternalSparsePathEnvelopeTargets (z suc rawCons unary)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename unaryRename)
open NumberedWindowInternalSparseFieldParser (scratchTable atRaw nextRaw)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalLiteralTypedMemoChildClosedProof (typedPairRename)
open NumberedWindowInternalAuxExchangeKeyChecks (exact_OpenRawConsBounds)
open Paper16AccessibilityMilestoneStructuralStackRawRankProjectionProofV1 (exact_RawRankColumnLookup)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRawRequirementsTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRankProjectionProofV1 (exact_LexicalRankProjection)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalArgsConsTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem atKnownTable (F Ann AnnArgs DeclArgs : Program 1)
    (head tail old headOut tailOut joined : OTerm α)
    (table : D B Γ (programGraph (scratchTable requirementBase (requirementTableStep F Ann AnnArgs DeclArgs))
      old ![pairTerm head tail,z,z]))
    (headRun : D B Γ (unary (selectedTermRequirements F Ann AnnArgs DeclArgs) headOut head))
    (tailRun : D B Γ (unary (selectedArgsRequirements F Ann AnnArgs DeclArgs) tailOut tail)) :
    D B Γ (unary (selectedArgsRequirements F Ann AnnArgs DeclArgs) joined (rawCons head tail)) ↔
      D B Γ (graph2 joinRequirements joined headOut tailOut) := by
  let p := pairTerm head tail
  let raw := rawCons head tail
  let xs : Fin 4 → OTerm α := ![p,old,z,z]
  let stage := requirementTableStep F Ann AnnArgs DeclArgs
  let termRow := requirementRoute F (requirementTermRows Ann AnnArgs DeclArgs)
  let H := atRaw cellHead
  let T := atRaw cellTail
  let arm : Program 4 := .composition joinRequirements ![termRequirements H,argsRequirements T]
  have rawAt : D B Γ (programGraph nextRaw raw xs) :=
    unaryValue .succ (.projection 0) raw p xs (successorValue ![p]) (projectionValue 0 xs)
  obtain ⟨cell⟩ := canonicalCell (body := B) (Γ := Γ) head tail
  have good : D B Γ (programGraph (atRaw cellGood) (suc z) xs) :=
    unaryValue cellGood nextRaw (suc z) raw xs ⟨Derivation.conjunctionLeft cell⟩ rawAt
  have headAt : D B Γ (programGraph H head xs) :=
    unaryValue cellHead nextRaw head raw xs
      ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight cell)⟩ rawAt
  have tailAt : D B Γ (programGraph T tail xs) :=
    unaryValue cellTail nextRaw tail raw xs
      ⟨Derivation.conjunctionRight (Derivation.conjunctionRight cell)⟩ rawAt
  have ranks := exact_OpenRawConsBounds B α Γ head tail
  have h : D B Γ (programGraph (termRequirements H) headOut xs) :=
    (exact_RawRankColumnLookup requirementBase stage H left B α Γ p old head headOut table ranks.1 headAt).mpr headRun
  have t : D B Γ (programGraph (argsRequirements T) tailOut xs) :=
    (exact_RawRankColumnLookup requirementBase stage T right B α Γ p old tail tailOut table ranks.2 tailAt).mpr tailRun
  have projected :
      (D B Γ (unary (selectedArgsRequirements F Ann AnnArgs DeclArgs) joined raw) ↔
        D B Γ (programGraph requirementArgsRow joined xs)) :=
    exact_LexicalRankProjection false requirementBase termRow requirementArgsRow B α Γ p old joined table
  refine projected.trans ⟨?_,?_⟩
  · intro saw
    have result := successorBranchElim (atRaw cellGood) (constantZero 4) arm joined z xs good saw
    exact binaryRecover joinRequirements (termRequirements H) (argsRequirements T)
      joined headOut tailOut xs result h t
  · intro joinedAt
    have result := binaryValue joinRequirements (termRequirements H) (argsRequirements T)
      joined headOut tailOut xs joinedAt h t
    exact successorBranchIntro (atRaw cellGood) (constantZero 4) arm joined z xs good result

set_option maxHeartbeats 680000 in
theorem exact_OpenLexicalArgsCons : OpenLexicalArgsCons := by
  intro F Ann AnnArgs DeclArgs B α Γ head tail ho tailResult joined TermReq ArgsReq headRun tailRun
  let stage := requirementTableStep F Ann AnnArgs DeclArgs
  let src := unary ArgsReq joined (rawCons head tail)
  let dst := graph2 joinRequirements joined ho tailResult
  have withTable (goal : Formula α)
      (consume : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)),
        (∀ f ∈ Γ, f.relabel j ∈ Δ) →
        (D B Δ (src.relabel j) ↔ D B Δ (dst.relabel j)) →
        D B Δ (goal.relabel j)) : D B Γ goal := by
    apply programCases (scratchTable requirementBase stage) ![pairTerm head tail,z,z] goal
    intro β j Δ old keep table
    simp only [tripleInputsRename,typedPairRename,zRelabel] at table
    have h := renameInto headRun j Δ keep
    have t := renameInto tailRun j Δ keep
    simp only [unaryRename] at h t
    apply consume β j Δ keep
    simpa only [src,dst,unaryRename,rawConsRename,graph2Rename] using
      atKnownTable F Ann AnnArgs DeclArgs (head.relabel j) (tail.relabel j) old
        (ho.relabel j) (tailResult.relabel j) (joined.relabel j) table h t
  exact ⟨fun h => withTable dst (fun β j Δ keep law => law.mp (renameInto h j Δ keep)),
    fun h => withTable src (fun β j Δ keep law => law.mpr (renameInto h j Δ keep))⟩

#print axioms exact_OpenLexicalArgsCons

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalArgsConsProofV1
