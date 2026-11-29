module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWindowsTargetsV3
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalLambdaSourceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierShapeLeafProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleLambdaWindowProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCoherentErasureProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedContextProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedGrammarLambdaOwnTermPartProof

/-! Frozen target SHA-256 0b12a305e27e32dc8bd6b27e253c151735fb383d2525a08bf0c834436c4f43a9. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWindowsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionRecover)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalCoverNamedLeafMeasureTargets (namedMeasureBase)
open NumberedWindowInternalCoverSelectedGrammarLambdaOwnTermPartProof (lambdaRename)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePassWindowSyntaxProof (windowRename)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalLambdaSourceProofV1 (exact_OpenLexicalLambdaSource)
open Paper16AccessibilityMilestoneBetaTargetProgramLexicalCoherentFreshTargetsV3 (lexicalFormer)
open Paper16AccessibilityMilestoneCarrierShapeLeafProofV2 (exact_UnitAuxSyntaxHeaders)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneCommonTupleLambdaWindowProofV1 (exact_OpenLexicalLambdaBodyWindow)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureTargetsV1 (actualTermMeasure)
open Paper16AccessibilityMilestoneStructuralStackCoherentErasureProofV1 (exact_CoherentWindowErasure)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1 (exchangeImageUnaryRename)
open Paper16AccessibilityMilestoneStructuralStackTypedContextProofV1 (exact_TypedContextGuardPush)
open Paper16AccessibilityMilestoneStructuralStackTypedContextTargetsV1 (typedContextGuard)
open Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWindowsTargetsV3

attribute [local irreducible] programGraph

set_option maxHeartbeats 540000 in
theorem exact_OpenStatLambdaBodyWindows : OpenStatLambdaBodyWindows := by
  intro S K F Decl DA R TV HV fallback s Pl V Q decl headers B α Γ ctx ty d a b goal cv left right use
  let M := namedMeasureBase (actualTermMeasure fallback)
  have lexical := exact_CoherentWindowErasure s F Decl DA R HV V TV M
    (lexicalFormer s F Decl DA R TV HV) (exact_UnitAuxSyntaxHeaders V TV headers)
    B α Γ ctx ty (lambdaTerm d a) left
  apply exact_OpenLexicalLambdaSource s F Decl DA R TV HV B α Γ ctx d a ty goal lexical
  intro β j Δ cod keep tyEq guards _
  let c := ctx.relabel j
  let dom := d.relabel j
  let parentTy := ty.relabel j
  let arrow := rawCons dom cod
  have oldCv := renameInto cv j Δ keep
  simp only [exchangeImageUnaryRename,sucRelabel,zRelabel] at oldCv
  obtain ⟨ok⟩ := conjunctionRecover TV _ ![dom] guards.1
  have pushed := exact_TypedContextGuardPush TV B β Δ dom c ⟨Derivation.conjunctionLeft ok⟩ oldCv
  have retape (raw : OTerm β) (held : D B Δ (windowAt Q c parentTy raw)) :
      D B Δ (windowAt Q c arrow raw) :=
    inputsTransport Q (suc z) ![c,parentTy,raw] ![c,arrow,raw]
      (fun i => Fin.cases ⟨refl c⟩ (Fin.cases tyEq (Fin.cases ⟨refl raw⟩ (fun k => Fin.elim0 k))) i) held
  have left' : D B Δ (windowAt Q c parentTy (lambdaTerm dom (a.relabel j))) := by
    have h := renameInto (show D B Γ (windowAt Q ctx ty (lambdaTerm d a)) from left) j Δ keep
    simpa only [windowRename,lambdaRename,c,dom,parentTy] using h
  have right' : D B Δ (windowAt Q c parentTy (lambdaTerm dom (b.relabel j))) := by
    have h := renameInto (show D B Γ (windowAt Q ctx ty (lambdaTerm d b)) from right) j Δ keep
    simpa only [windowRename,lambdaRename,c,dom,parentTy] using h
  have leftBody := exact_OpenLexicalLambdaBodyWindow S K F Decl DA R TV HV fallback decl headers
    B β Δ c dom cod (a.relabel j) (retape (lambdaTerm dom (a.relabel j)) left')
  have rightBody := exact_OpenLexicalLambdaBodyWindow S K F Decl DA R TV HV fallback decl headers
    B β Δ c dom cod (b.relabel j) (retape (lambdaTerm dom (b.relabel j)) right')
  exact use β j Δ cod keep tyEq pushed leftBody rightBody

#print axioms exact_OpenStatLambdaBodyWindows

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWindowsProofV1
