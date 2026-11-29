module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectTypedApplyTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalEarlierGuardsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleLambdaTypeCodeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeJoinedLeastProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectApplyProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectTypeProofV1
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowActualPairAlgorithmChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowOriginalProbeTotalChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralStrictForkRetapeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralStrictMeasuredMemoTransportProof

/-! Frozen target SHA-256 6fd2e42c310f7922c97b97b5c8156912969061d5417adde417385843f1bb9f85. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectTypedApplyProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalControlGraphSupportProof (outputTransport)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowOriginalProbeTotalChecks (exact_FormulaTypeCoding)
open NumberedWindowInternalFreshProbeDispatchOriginalWindowTargets (sourceWindow)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralFiniteScalarGuardProof (finiteCodes)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralStrictForkRetapeProof (exact_OpenStrictMemberRetape exact_OpenStrictArrowRetape)
open NumberedWindowInternalLiteralStrictMeasuredMemoTransportProof (exact_OpenBiAuxTypeEvidence)
open NumberedWindowInternalLiteralTypeMembershipTargets (literalMembership)
open NumberedWindowInternalProbeTargets (typeCode)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowOriginalComputabilityFormulaTargets (formulaType)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalEarlierGuardsProofV1 (exact_OpenLexicalFiniteMember)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneCommonTupleLambdaTypeCodeProofV1 (exact_LiteralArrowTypeCode)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackCoherentWindowTargetsV3 (finiteTypeProgram)
open Paper16AccessibilityMilestoneStructuralStackExchangeJoinedLeastProofV1 (exact_JoinedStructuralLeastLaws)
open Paper16AccessibilityMilestoneWrappedJoinedSelectApplyProofV1 (exact_SelectApplyAtPhysicalLeast)
open Paper16AccessibilityMilestoneWrappedJoinedSelectTypeProofV1 (exact_OpenCommonSelectChosenType)
open Paper16AccessibilityMilestoneWrappedJoinedSelectTypedApplyTargetsV1

attribute [local irreducible] programGraph

private theorem compiledType (τ : Ty) : typeCode (formulaType τ) = encodeTy τ := by
  induction τ with
  | ground => rfl
  | arrow σ τ hσ hτ =>
    simp [typeCode,formulaType,encodeTy,hσ,hτ,NumberedWindowActualPairAlgorithmChecks.currentPair]

private theorem sameCodes (K : List Ty) : finiteCodes (sourceWindow K) = K.map encodeTy := by
  simp only [finiteCodes,sourceWindow,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro τ _
  exact exact_FormulaTypeCoding τ

private theorem addressTypeChange {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
    (ctx left right selected : OTerm α) (typed : D B Γ (eqn left right)) :
    D B Γ (eqn (addressTerm ctx left selected) (addressTerm ctx right selected)) := by
  let tail := rawCons selected z
  let tag : OTerm α := numeral 3
  have moved := exact_OpenStrictArrowRetape left tail right tail typed ⟨refl tail⟩
  have cell := exact_OpenStrictArrowRetape ctx (rawCons left tail) ctx (rawCons right tail) ⟨refl ctx⟩ moved
  exact exact_OpenStrictArrowRetape tag (rawCons ctx (rawCons left tail))
    tag (rawCons ctx (rawCons right tail)) ⟨refl tag⟩ cell

set_option maxHeartbeats 800000 in
theorem exact_OpenCommonPhysicalSelectApply : OpenCommonPhysicalSelectApply := by
  intro S K F Decl DA R TV HV fallback s Pl Tg base V Va H Pex X baseM C Q Base E L cv i
    headers ranks σ τ fn arg B α Γ xs ctx rawFn rawArg f a selected dom cod arrow raw qf qa out
    context typedFn typedArg typedParent fnLeast argLeast parentLeast fnRaw argRaw
  let codes := finiteCodes (sourceWindow K)
  let packed := rawCons dom cod
  have view : D B Γ (eqn arrow packed) := by
    simpa only [arrow,packed,dom,cod,compiledType] using exact_LiteralArrowTypeCode B α Γ σ τ
  have listed (ty seed : OTerm α) (held : D B Γ (windowAt Q ctx ty seed)) :
      D B Γ (literalMembership codes ty) := by
    rw [show codes = K.map encodeTy from sameCodes K]
    have actual := (exact_OpenCommonSelectChosenType S K F Decl DA R TV HV fallback headers B α Γ ctx ty seed held).2
    exact (exact_OpenLexicalFiniteMember (K.map encodeTy) B α Γ ty).mp actual
  have arrowType := exact_OpenStrictMemberRetape codes arrow packed view (listed arrow rawFn typedFn)
  have domType := listed dom rawArg typedArg
  have codType := listed cod raw typedParent
  have guards := exact_OpenBiAuxTypeEvidence s (finiteTypeProgram s TV) TV dom cod
    (ranks B α Γ dom domType).1 (ranks B α Γ cod codType).1
  have fnLeast' : G B Γ L (suc f) ![ctx,packed,rawFn] :=
    inputsTransport L (suc f) ![ctx,arrow,rawFn] ![ctx,packed,rawFn]
      (fun j => Fin.cases ⟨refl ctx⟩ (Fin.cases view (Fin.cases ⟨refl rawFn⟩ (fun n => Fin.elim0 n))) j) fnLeast
  have fnRaw' : G B Γ fn (addressTerm ctx packed f) xs :=
    outputTransport fn qf (addressTerm ctx packed f) xs (addressTypeChange ctx arrow packed f view) fnRaw
  obtain ⟨reverse,ends,stable,report⟩ := exact_JoinedStructuralLeastLaws s Pex base Tg V TV fallback
  exact exact_SelectApplyAtPhysicalLeast s X base Tg V TV baseM cv TV codes reverse ends stable report
    fn arg B α Γ xs ctx dom cod rawFn rawArg f a selected guards context (ranks B α Γ packed arrowType).2
    (ranks B α Γ dom domType).2 arrowType domType typedParent parentLeast fnLeast' argLeast fnRaw' argRaw

#print axioms exact_OpenCommonPhysicalSelectApply

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectTypedApplyProofV1
