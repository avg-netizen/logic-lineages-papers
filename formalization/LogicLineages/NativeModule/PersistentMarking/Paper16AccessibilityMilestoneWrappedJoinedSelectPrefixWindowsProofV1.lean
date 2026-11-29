module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectPrefixWindowsTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalAuxiliarySourceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCoherentErasureProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextLexicalRawReportsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLexicalFormerHeadGrammarProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleLambdaTypeCodeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierShapeLeafProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowOriginalFixedSettingsProof
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowActualPairAlgorithmChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePassWindowSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphStepSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.GuardedSourceSyntaxProof

/-! Frozen target SHA-256 13d38fd8bf378c742fd1e34d392fbdcb0ab0981be59d9a29c7ba8924aec9db5d. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectPrefixWindowsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalRecursionGraphStepSyntaxProof (conjunctionRename)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowInternalCoverNamedLeafMeasureTargets (namedMeasureBase)
open NumberedWindowInternalProbeTargets (typeCode)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePassWindowSyntaxProof (windowRename)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open NumberedWindowOriginalComputabilityFormulaTargets (formulaType)
open NumberedWindowOriginalFixedSettingsProof (exact_FixedGrammarTypeInclusion)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalAuxiliarySourceProofV1 (exact_OpenLexicalAuxiliarySource)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1 (typedTermPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftTargetsV1 (zeroShiftSyntax)
open Paper16AccessibilityMilestoneBetaTargetProgramLexicalCoherentFreshTargetsV3 (lexicalFormer lexicalFreshWindow)
open Paper16AccessibilityMilestoneBetaTargetProgramLexicalFormerHeadGrammarProofV1 (exact_FixedHeadResultGrammar)
open Paper16AccessibilityMilestoneCarrierShapeLeafProofV2 (exact_UnitAuxSyntaxHeaders)
open Paper16AccessibilityMilestoneCarrierShapeTargetsV2 (HeaderedSyntaxLeaf)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneCommonTupleLambdaTypeCodeProofV1 (exact_LiteralArrowTypeCode)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureTargetsV1 (actualTermMeasure)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextLexicalRawReportsProofV1 (exact_OpenLexicalMeasuredRawReports)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (DeclarationTypeFit)
open Paper16AccessibilityMilestoneStructuralStackCoherentErasureProofV1 (exact_CoherentWindowErasure)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andI andL andR)
open Paper16AccessibilityMilestoneWrappedJoinedSelectPrefixTermsTargetsV1
  (rawSelectOwnerTerm rawSelectApplyTerm rawSelectPrefixTerm)
open Paper16AccessibilityMilestoneWrappedJoinedSelectPrefixWindowsTargetsV2
open Spine (ArrowPrefix)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem compiledType (τ : Ty) : typeCode (formulaType τ) = encodeTy τ := by
  induction τ with
  | ground => rfl
  | arrow σ τ hσ hτ =>
    simp [typeCode,formulaType,encodeTy,hσ,hτ,NumberedWindowActualPairAlgorithmChecks.currentPair]

private theorem operands (S : Spine.Signature) (K : List Ty) (F Decl DA R TV HV fallback : Program 1)
    (decl : DeclarationTypeFit Decl)
    (headers : HeaderedSyntaxLeaf (zeroShiftSyntax
      (typedTermPrograms (fixed S K) F Decl DA R TV HV).syntaxGuard TV))
    (σ τ : Ty) (ctx fn arg : OTerm α)
    (held : D B Γ (windowAt
      (lexicalFreshWindow (fixed S K) F Decl DA R TV HV (namedMeasureBase (actualTermMeasure fallback)))
      ctx (numeral (encodeTy τ)) (rawSelectApplyTerm σ τ fn arg))) :
    let Q := lexicalFreshWindow (fixed S K) F Decl DA R TV HV (namedMeasureBase (actualTermMeasure fallback))
    D B Γ (windowAt Q ctx (numeral (encodeTy (.arrow σ τ))) fn) ∧
      D B Γ (windowAt Q ctx (numeral (encodeTy σ)) arg) := by
  intro Q
  let s := fixed S K
  let P := typedTermPrograms s F Decl DA R TV HV
  let V := zeroShiftSyntax P.syntaxGuard TV
  let M := namedMeasureBase (actualTermMeasure fallback)
  let d : OTerm α := numeral (encodeTy σ)
  let u : OTerm α := numeral (encodeTy τ)
  let ft : OTerm α := numeral (encodeTy (.arrow σ τ))
  let goal := windowAt Q ctx ft fn ⊓ windowAt Q ctx d arg
  have lexical := exact_CoherentWindowErasure s F Decl DA R HV V TV M
    (lexicalFormer s F Decl DA R TV HV) (exact_UnitAuxSyntaxHeaders V TV headers)
    B α Γ ctx u (auxiliaryTerm d u fn arg) held
  have pair : D B Γ goal := by
    apply exact_OpenLexicalAuxiliarySource s F Decl DA R TV HV B α Γ ctx d u fn arg u goal lexical
    intro β j Δ _ _ _ _ first second
    let c := ctx.relabel j
    let fn' := fn.relabel j
    let arg' := arg.relabel j
    let dom := d.relabel j
    let cod := u.relabel j
    let arrow := ft.relabel j
    have read := exact_OpenLexicalMeasuredRawReports s (exact_FixedGrammarTypeInclusion S K)
      F Decl DA R TV HV fallback (exact_FixedHeadResultGrammar S K Decl decl) B β Δ
    have fKnown := (read c (rawCons dom cod) fn' first).1
    have aKnown := (read c dom arg' second).1
    have same : D B Δ (eqn (rawCons dom cod) arrow) := by
      simpa only [d,u,ft,dom,cod,arrow,numeralRename,compiledType] using
        (exact_LiteralArrowTypeCode B β Δ σ τ).map ID1Completion.InternalTagArithmeticSupportProof.symm
    have typedFn := inputsTransport Q (suc z) ![c,rawCons dom cod,fn'] ![c,arrow,fn']
      (fun i => Fin.cases ⟨refl c⟩ (Fin.cases same (Fin.cases ⟨refl fn'⟩ (fun noIndex => Fin.elim0 noIndex))) i) fKnown
    simp only [goal,conjunctionRename,windowRename]
    exact andI typedFn aKnown
  exact ⟨andL pair,andR pair⟩

set_option maxHeartbeats 1100000 in
theorem exact_OpenSelectOwnedPrefixWindows : OpenSelectOwnedPrefixWindows := by
  intro S K F Decl DA R TV HV fallback s Pl V baseM Q decl headers domains τ B α Γ ctx r f k bs es chosen typed shape
  let returned := rawSelectPrefixTerm f k bs es τ chosen domains
  have exactTarget := inputsTransport Q (suc z) ![ctx,numeral (encodeTy τ),r] ![ctx,numeral (encodeTy τ),returned]
    (fun i => Fin.cases ⟨refl ctx⟩ (Fin.cases ⟨refl _⟩ (Fin.cases shape (fun noIndex => Fin.elim0 noIndex))) i) typed
  clear shape typed r
  induction domains generalizing chosen with
  | nil => exact exactTarget
  | cons σ tail ih =>
    let cod := ArrowPrefix tail τ
    let owned := rawSelectOwnerTerm f k bs es σ
    let next := rawSelectApplyTerm σ cod chosen owned
    have children := ih next exactTarget
    have atNext : D B Γ (windowAt Q ctx (numeral (encodeTy cod)) next) := by
      cases tail
      · exact children
      · exact children.1
    have first := operands S K F Decl DA R TV HV fallback decl headers σ cod ctx chosen owned atNext
    exact ⟨first.1,first.2,children⟩

#print axioms exact_OpenSelectOwnedPrefixWindows

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectPrefixWindowsProofV1
