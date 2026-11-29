module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalEarlierAuxTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalEarlierScopeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalEarlierGuardsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalAuxiliarySourceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverStrictAuxIntroduceProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralStrictSealedWindowProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseApplicationOutputCoreReportSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePassWindowSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationStepPeelSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalEarlierAuxProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalApplicationStepPeelSupportProof (andIntro andLeft andRight)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePassWindowSyntaxProof (windowRename)
open NumberedWindowInternalSparseApplicationOutputCoreReportSyntaxProof (auxiliaryRename)
open NumberedWindowInternalSettingsGrammarGuardDefinitions (refitGuard)
open NumberedWindowInternalLiteralStrictMeasuredMemoTransportProof (selectedBiAuxType)
open NumberedWindowInternalStrictAuxWindowTargets (strictAuxChildren)
open NumberedWindowInternalCoverStrictAuxIntroduceProof (exact_OpenCoverStrictAuxIntroduce)
open NumberedWindowInternalLiteralStrictSealedWindowProof (strictWindowTypeMove)
open Paper16AccessibilityMilestoneRawDepthChildProofV1 (exact_PackedRawFieldBound)
open Paper16AccessibilityMilestoneStructuralStackCoherentWindowTargetsV3 (finiteTypeProgram lexicalBase)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalEarlierNonAtomTargetsV1 (earlierFitted earlierSeed)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalEarlierScopeProofV1
  (earlierLexicalBelowRename exact_EarlierLexicalEarlier)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalEarlierGuardsProofV1 (exact_OpenLexicalEarlierTypeReports)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalAuxiliarySourceProofV1 (exact_OpenLexicalAuxiliarySource)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalEarlierAuxTargetsV1

attribute [local irreducible] programGraph

set_option maxHeartbeats 640000 in
theorem exact_OpenLexicalEarlierAuxiliary : OpenLexicalEarlierAuxiliary := by
  intro s inclusion F Decl DA R TV HV B α Γ ctx dom cod fn arg ty P Q raw smaller source
  let goal := windowAt Q ctx ty raw
  let Tg := selectedBiAuxType s (finiteTypeProgram s TV) TV
  let A := earlierFitted s (earlierSeed (lexicalBase P) Tg)
  apply exact_OpenLexicalAuxiliarySource s F Decl DA R TV HV B α Γ ctx dom cod fn arg ty goal source
  intro β j Δ keep same typeOK members fnSource argSource
  let x := ctx.relabel j
  let d := dom.relabel j
  let c := cod.relabel j
  let f := fn.relabel j
  let a := arg.relabel j
  let r := auxiliaryTerm d c f a
  have prior := renameInto smaller j Δ keep
  simp only [earlierLexicalBelowRename,raw,auxiliaryRename] at prior
  have dOK := exact_OpenLexicalEarlierTypeReports s inclusion TV B β Δ d (andLeft typeOK) (andLeft members)
  have cOK := exact_OpenLexicalEarlierTypeReports s inclusion TV B β Δ c (andRight typeOK) (andRight members)
  have fnLess := exact_PackedRawFieldBound B β Δ (numeral 6) [d,c,f,a] f (by simp)
  have argLess := exact_PackedRawFieldBound B β Δ (numeral 6) [d,c,f,a] a (by simp)
  have fnWindow : D B Δ (windowAt Q x (rawCons d c) f) :=
    exact_EarlierLexicalEarlier P Q r f x (rawCons d c) fnLess prior fnSource
  have argWindow : D B Δ (windowAt Q x d a) :=
    exact_EarlierLexicalEarlier P Q r a x d argLess prior argSource
  have children : D B Δ (strictAuxChildren A (refitGuard s Tg) x d c f a) :=
    andIntro (andIntro dOK.earlier cOK.earlier) (andIntro fnWindow argWindow)
  have actual : D B Δ (windowAt Q x c r) :=
    exact_OpenCoverStrictAuxIntroduce A (refitGuard s Tg) B β Δ x d c f a children
  simp only [goal,raw,windowRename,auxiliaryRename]
  exact strictWindowTypeMove Q x c (ty.relabel j) r (same.map symm) actual

#print axioms exact_OpenLexicalEarlierAuxiliary

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalEarlierAuxProofV1
