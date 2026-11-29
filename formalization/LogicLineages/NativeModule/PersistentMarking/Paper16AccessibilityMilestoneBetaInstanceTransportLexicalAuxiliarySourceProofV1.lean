module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalAuxiliarySourceTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalAuxiliaryInputsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalPairSourceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixLambdaProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicCasesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicIntroProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalJoinReportProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmissionOpenProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAnnotationOpenProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseApplicationOutputCoreReportSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationStepPeelSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalAuxiliarySourceProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalApplicationStepPeelSupportProof (andIntro andLeft andRight)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionRecover)
open ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof (graph2Rename)
open ID1Completion.InternalRecursionGraphStepSyntaxProof (conjunctionRename)
open ID1Completion.InternalControlGraphSupportProof (valueUnique outputTransport programRename)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqnRelabel sucRelabel zRelabel)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons suc z)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename rawConsRename inputsRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (parserRename)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open NumberedWindowInternalSparseApplicationOutputCoreReportSyntaxProof (auxiliaryRename)
open Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3 (literalMember)
open Paper16AccessibilityMilestoneStructuralStackAdmissionOpenTargetsV1 (valid)
open Paper16AccessibilityMilestoneStructuralStackAdmissionOpenProofV1 (exact_GuardApplication)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (annType annArgs)
open Paper16AccessibilityMilestoneStructuralStackAnnotationOpenProofV1 (exact_AnnotationApplicationTerm)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixLambdaProofV1 (lexicalReportRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (lexicalReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicCasesProofV1 (exact_OpenLexicalIntrinsicCases)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicIntroProofV1 (exact_OpenLexicalIntrinsicIntro)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalPairSourceProofV1 (exact_OpenLexicalUnaryPairCases)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalAuxiliaryInputsProofV1 (exact_OpenLexicalAuxiliaryInputs)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRequirementsTargetsV1 (requirementsHold)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalJoinReportProofV1 (exact_OpenLexicalJoinHolds)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalAuxiliarySourceTargetsV1

attribute [local irreducible] programGraph

set_option maxHeartbeats 960000 in
theorem exact_OpenLexicalAuxiliarySource : OpenLexicalAuxiliarySource := by
  intro s F Decl DA R TV HV B α Γ ctx dom cod fn arg ty goal P source use
  let Ann := annType F Decl
  let Args := annArgs F Decl
  let T := literalMember s.window.1
  let H := literalMember s.window.2
  apply exact_OpenLexicalUnaryPairCases Ann Ann B α Γ fn arg goal
  intro β j Δ fnTy argTy keep fnAnn argAnn
  have old := renameInto source j Δ keep
  simp only [lexicalReportRename,auxiliaryRename] at old
  apply exact_OpenLexicalIntrinsicCases B β Δ P.syntaxGuard P.annotation P.admission P.requirements
    (ctx.relabel j) (auxiliaryTerm (dom.relabel j) (cod.relabel j) (fn.relabel j) (arg.relabel j))
    (ty.relabel j) (goal.relabel j) old
  intro γ k Ξ parsed need stay data
  let m := k ∘ j
  let d := dom.relabel m
  let c := cod.relabel m
  let f := fn.relabel m
  let a := arg.relabel m
  let x := ctx.relabel m
  let fType := fnTy.relabel k
  let aType := argTy.relabel k
  have retain : ∀ q ∈ Γ, q.relabel m ∈ Ξ := by
    intro q mem
    exact (formulaRelabelComposition j k q) ▸ stay (q.relabel j) (keep q mem)
  have fSeen := renameInto fnAnn k Ξ stay
  have aSeen := renameInto argAnn k Ξ stay
  simp only [unaryRename,Term.relabel_relabel] at fSeen aSeen
  have changed := data.2.2.1
  have raw := data.1
  have live := data.2.1
  have positive := data.2.2.2.1
  have p := data.2.2.2.2.1
  have h := data.2.2.2.2.2
  simp only [auxiliaryRename,Term.relabel_relabel] at changed raw live positive
  simp only [Term.relabel_relabel] at p h
  have tyEq := valueUnique Ann (ty.relabel m) c ![auxiliaryTerm d c f a] changed
    (exact_AnnotationApplicationTerm F Decl B γ Ξ d c f a)
  have valid := (exact_GuardApplication Ann TV HV (constantOne 1) B γ Ξ d c f a).mp raw
  have admittedRaw := (exact_GuardApplication Ann (conjunction TV T) (conjunction HV H) T B γ Ξ d c f a).mp live
  have typedTypes := andIntro (andLeft valid) (andLeft (andRight valid))
  obtain ⟨liveDom⟩ := conjunctionRecover TV T ![d] (andLeft admittedRaw)
  obtain ⟨liveCod⟩ := conjunctionRecover TV T ![c] (andLeft (andRight admittedRaw))
  have typeMembers := andIntro ⟨Derivation.conjunctionRight liveDom⟩ ⟨Derivation.conjunctionRight liveCod⟩
  rw [formulaRelabelComposition]
  apply exact_OpenLexicalAuxiliaryInputs R Ann Args DA B γ Ξ d c f a fType aType need (goal.relabel m)
    fSeen aSeen positive
  intro δ l Ω fNeed aNeed keep' fEq aEq fReq aReq appended
  let whole := l ∘ m
  let d' := d.relabel l
  let c' := c.relabel l
  let f' := f.relabel l
  let a' := a.relabel l
  let x' := x.relabel l
  have retain' : ∀ q ∈ Γ, q.relabel whole ∈ Ω := by
    intro q mem
    exact (formulaRelabelComposition m l q) ▸ keep' (q.relabel m) (retain q mem)
  have arbitraryF := renameInto fSeen l Ω keep'
  have arbitraryA := renameInto aSeen l Ω keep'
  simp only [unaryRename] at arbitraryF arbitraryA
  have knownF := outputTransport Ann (fType.relabel l) (rawCons d' c') ![f'] fEq arbitraryF
  have knownA := outputTransport Ann (aType.relabel l) d' ![a'] aEq arbitraryA
  have validF := renameInto (andLeft (andRight (andRight valid))) l Ω keep'
  have validA := renameInto (andRight (andRight (andRight valid))) l Ω keep'
  have liveF := renameInto (andLeft (andRight (andRight admittedRaw))) l Ω keep'
  have liveA := renameInto (andRight (andRight (andRight admittedRaw))) l Ω keep'
  simp only [Paper16AccessibilityMilestoneStructuralStackAdmissionOpenTargetsV1.valid,programRename,inputsRename,sucRelabel,zRelabel] at validF validA liveF liveA
  have parser := renameInto p l Ω keep'
  have slots := renameInto h l Ω keep'
  simp only [parserRename,sucRelabel] at parser
  simp only [requirementsHold,graph2Rename,sucRelabel,zRelabel] at slots
  have needs := (exact_OpenLexicalJoinHolds B δ Ω fNeed aNeed (need.relabel l) x' appended).mp slots
  have typedF := exact_OpenLexicalIntrinsicIntro B δ Ω P.syntaxGuard P.annotation P.admission P.requirements
    x' f' (rawCons d' c') (parsed.relabel l) fNeed ⟨validF,liveF,knownF,fReq,parser,andLeft needs⟩
  have typedA := exact_OpenLexicalIntrinsicIntro B δ Ω P.syntaxGuard P.annotation P.admission P.requirements
    x' a' d' (parsed.relabel l) aNeed ⟨validA,liveA,knownA,aReq,parser,andRight needs⟩
  have typeEq := renameInto tyEq l Ω keep'
  have types := renameInto typedTypes l Ω keep'
  have members := renameInto typeMembers l Ω keep'
  simp only [eqnRelabel,c,Term.relabel_relabel] at typeEq
  simp only [conjunctionRename,Paper16AccessibilityMilestoneStructuralStackAdmissionOpenTargetsV1.valid,
    programRename,inputsRename,unaryRename,sucRelabel,zRelabel,d,c,Term.relabel_relabel] at types members
  rw [formulaRelabelComposition]
  exact use δ whole Ω retain' typeEq types members
    (by simpa only [lexicalReport,whole,d',c',f',x',d,c,f,x,Term.relabel_relabel] using typedF)
    (by simpa only [lexicalReport,whole,d',a',x',d,a,x,Term.relabel_relabel] using typedA)

#print axioms exact_OpenLexicalAuxiliarySource

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalAuxiliarySourceProofV1
