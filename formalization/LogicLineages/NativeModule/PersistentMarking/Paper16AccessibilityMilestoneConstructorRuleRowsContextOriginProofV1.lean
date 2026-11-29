module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextOriginTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesBagsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalCoordinateChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalFunctionalRawRepackProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralCountEquivalenceProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralCountMembershipChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalScratchAppendOpenChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAccessibilityRulesProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalQuotientComparisonProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextOriginProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAccessibilityRulesProof (edgeIntroduction)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalControlGraphSupportProof (headTransport valueUnique)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalQuotientComparisonProof (orLeft orRight)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open ID1Completion.InternalTagArithmeticSupportProof (cancelSuc)
open ID1Completion.SourcePresentation (sourceBody)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowComputabilityFormulaTargets (accepts)
open NumberedWindowInternalCoordinateChecks (exact_CertificateRules)
open NumberedWindowInternalDirectCoreTargets (dCore)
open NumberedWindowInternalDirectSharedTapeTargets (Reports)
open NumberedWindowInternalDirectTypedListTargets (jRaw)
open NumberedWindowInternalDirectTypedUnionLiteralJTargets (literalData)
open NumberedWindowInternalFunctionalRawRepack (repack)
open NumberedWindowInternalFunctionalRawRepackProof (exact_FunctionalRawRepackParser)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalLiteralCountEquivalenceProof (exact_LiteralObserverSymmetry)
open NumberedWindowInternalLiteralCountMembershipChecks (exact_OpenLiteralCountMembershipForward)
open NumberedWindowInternalLiteralOriginAndConsProof (exact_LiteralInstalledSuccessorOrigin)
open NumberedWindowInternalScratchAppendOpenChecks (exact_OpenScratchAppendMembership)
open NumberedWindowInternalScratchAppendOpenTargets (appendGraph appears)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalSparsePathEnvelope (applyUnary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (moveReport)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseScratchMembership (scratchMember)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsProofV1 (exact_BagMemberArgument)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (scratchBag coordinateBag constructorArgument)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextOriginTargetsV1
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andL andR)

attribute [local irreducible] programGraph

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem parseBag (p : Program 1) (owner raw code : OTerm α)
    (physical : Nonempty (Derivation B Γ (unary (applyUnary repack p) raw owner)))
    (scratch : Nonempty (Derivation B Γ (unary p code owner))) :
    Nonempty (Derivation B Γ (unary parser (suc code) raw)) := by
  have copied : Nonempty (Derivation B Γ (unary repack raw code)) := by
    apply compositionRecover repack (fun _ => p) raw ![owner] ![code] physical
    intro i
    obtain rfl := Fin.eq_zero i
    exact scratch
  exact exact_FunctionalRawRepackParser raw code copied

private theorem fromSource (i : Program 1) (slot : Program 3) (types : List Nat) (extra : Bool)
    (x source actual known key k d combined : OTerm α)
    (parsed : Nonempty (Derivation B Γ (unary parser (suc actual) source)))
    (theCode : Nonempty (Derivation B Γ (unary parser (suc known) source)))
    (got : Nonempty (Derivation B Γ (unary (scratchBag i slot types extra) known x)))
    (joined : Nonempty (Derivation B Γ (appendGraph combined k d)))
    (perm : Nonempty (Derivation B Γ (programGraph permutation (suc z) ![actual,combined])))
    (inside : Nonempty (Derivation B Γ (appears k d key))) :
    Nonempty (Derivation B Γ (programGraph (constructorArgument i slot types) (suc z) ![x,key])) := by
  have appended := exact_OpenScratchAppendMembership B α Γ k d combined key joined inside
  have sourceMember := exact_OpenLiteralCountMembershipForward B α Γ combined actual key
    (exact_LiteralObserverSymmetry actual combined perm) appended
  obtain ⟨same⟩ := valueUnique parser (suc actual) (suc known) ![source] parsed theCode
  have atKnown : Nonempty (Derivation B Γ (memberGraph known key)) :=
    headTransport scratchMember (suc z) actual known ![key] ⟨cancelSuc same⟩ sourceMember
  exact exact_BagMemberArgument i slot types extra B α Γ x known key got atKnown

theorem exact_ContextArgumentOrigin : ContextArgumentOrigin := by
  intro S K W A c slot extra α Γ x y src dst w s t key goal ts raw p arg
    fromRaw intoRaw fromScratch intoScratch accepted inside kept inserted
  let B := sourceBody (literalData A.scalar A.path) c
  have before : Nonempty (Derivation B Γ (unary parser (suc s) src)) :=
    parseBag p x src s fromRaw fromScratch
  have after : Nonempty (Derivation B Γ (unary parser (suc t) dst)) :=
    parseBag p y dst t intoRaw intoScratch
  apply exact_LiteralInstalledSuccessorOrigin A.scalar A.path c α Γ src w dst t key goal accepted after inside
  · intro β j Δ keptCode remCode addCode a b k d additions outputs sk tp retain reports member
    have original := moveReport j Δ retain parser (suc s) src before
    have scratch := moveReport j Δ retain p s x fromScratch
    obtain ⟨part⟩ := member
    have sourceMem := fromSource A.scalar slot ts extra (x.relabel j) (src.relabel j) a
      (s.relabel j) (key.relabel j) k d sk reports.sourceParsed (by simpa only [
        ID1Completion.InternalTagArithmeticSyntaxProof.sucRelabel] using original)
      scratch reports.sourceAppend reports.sourceObserved ⟨orLeft part⟩
    exact kept β j Δ retain sourceMem
  · intro β j Δ keptCode remCode addCode a b k d additions outputs sk tp row dom cert retain reports picked values
    have original := moveReport j Δ retain parser (suc s) src before
    have scratch := moveReport j Δ retain p s x fromScratch
    have member := andL (andR values.original)
    have path := andR (andR values.original)
    obtain ⟨part⟩ := member
    have sourceMem := fromSource A.scalar slot ts extra (x.relabel j) (src.relabel j) a
      (s.relabel j) dom k d sk reports.sourceParsed (by simpa only [
        ID1Completion.InternalTagArithmeticSyntaxProof.sucRelabel] using original)
      scratch reports.sourceAppend reports.sourceObserved ⟨orRight part⟩
    have physical : Nonempty (Derivation B Δ (accepts A.path dom cert (key.relabel j))) := by
      unfold accepts
      unfold programGraph at path
      exact path
    have edgeCert := (exact_CertificateRules A.scalar (jRaw A.scalar) A.path
      (dCore A.scalar A.path permutation) false c B β Δ dom (key.relabel j) cert).2 physical
    exact inserted β j Δ dom retain sourceMem (edgeIntroduction edgeCert)

#print axioms exact_ContextArgumentOrigin

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextOriginProofV1
