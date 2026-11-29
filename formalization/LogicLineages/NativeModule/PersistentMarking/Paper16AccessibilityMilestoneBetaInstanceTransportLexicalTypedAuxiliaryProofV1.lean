module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalAuxiliaryRowProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAnnotationOpenProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmissionOpenProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseApplicationOutputCoreReportSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationStepPeelSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphStepSyntaxProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedAuxiliaryProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionAccept)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalApplicationStepPeelSupportProof (andIntro andLeft andRight)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalRecursionGraphStepSyntaxProof (conjunctionRename)
open ID1Completion.InternalTagArithmeticSyntaxProof (sucRelabel zRelabel)
open NumberedWindowInternalSparsePathEnvelopeTargets (z suc rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename unaryRename)
open NumberedWindowInternalSparseApplicationOutputCoreReportSyntaxProof (auxiliaryRename)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (annType annArgs)
open Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3 (literalMember)
open Paper16AccessibilityMilestoneStructuralStackAnnotationOpenProofV1 (exact_AnnotationApplicationTerm)
open Paper16AccessibilityMilestoneStructuralStackAdmissionOpenProofV1 (exact_GuardApplication)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalAuxiliaryRowProofV1 (exact_OpenLexicalAuxiliaryRequirements)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinProofV1 (exact_OpenLexicalTypedJoin)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1

set_option maxHeartbeats 670000 in
theorem exact_OpenLexicalTypedAuxiliary : OpenLexicalTypedAuxiliary := by
  intro s F Decl DA R TV HV B α Γ ctx dom cod fn arg P tv grammar f a
  apply exact_OpenLexicalTypedJoin P P P B α Γ ctx fn (rawCons dom cod) arg dom _ cod f a
  intro β j Δ _ _ fNeed aNeed joined keep dataF dataA join
  let Ann := annType F Decl
  let annArgs := annArgs F Decl
  let d := dom.relabel j
  let c := cod.relabel j
  let x := fn.relabel j
  let y := arg.relabel j
  let memberType := literalMember s.window.1
  have typed := renameInto tv j Δ keep
  have members := renameInto grammar j Δ keep
  simp only [conjunctionRename,unaryRename,sucRelabel,zRelabel] at typed members
  have valid := (exact_GuardApplication Ann TV HV (constantOne 1) B β Δ d c x y).mpr
    (andIntro (andLeft typed) (andIntro (andRight typed) (andIntro dataF.1 dataA.1)))
  have liveDom := conjunctionAccept TV memberType ![d] (andLeft typed) (andLeft members)
  have liveCod := conjunctionAccept TV memberType ![c] (andRight typed) (andRight members)
  have admittedRaw := (exact_GuardApplication Ann (conjunction TV memberType)
    (conjunction HV (literalMember s.window.2)) memberType B β Δ d c x y).mpr
      (andIntro liveDom (andIntro liveCod (andIntro dataF.2.1 dataA.2.1)))
  have annotation := exact_AnnotationApplicationTerm F Decl B β Δ d c x y
  have fnAnn := dataF.2.2.1
  simp only [rawConsRename] at fnAnn
  have req := (exact_OpenLexicalAuxiliaryRequirements R Ann annArgs DA B β Δ
    d c x y fNeed aNeed joined fnAnn dataA.2.2.1 dataF.2.2.2.1 dataA.2.2.2.1).mpr join
  simp only [auxiliaryRename]
  exact ⟨⟨valid,admittedRaw,annotation⟩,req⟩

#print axioms exact_OpenLexicalTypedAuxiliary

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedAuxiliaryProofV1
