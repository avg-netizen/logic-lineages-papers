module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatKnownPairTargetsV1
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticAddressAlgorithmChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticTyCodeProof
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowOriginalProbeTotalChecks
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalEarlierGuardsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatWitnessFuelScopeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectTypeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBoundedPeelReplayProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBoundedTerminalSupportProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatCountdownSyntaxProofV3
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatKnownPairReportsProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypeMembershipProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalFiniteBlocksSubstitutionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSquareRootArithmeticSupportProof

/-! Frozen target a8edc9d10a12e60ee054e3a53da666b8bb4b0a59bb31b9ca30bf437fc4c98651. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatKnownBoundedPairProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalFiniteBlocksSubstitutionProof (renameIdentity)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalOriginalOrderSyntaxProof (orderRename)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalSquareRootArithmeticSupportProof (rightSuccessor)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqnRelabel suc z sucRelabel zRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowArithmeticAddressAlgorithmChecks (exact_ExactTypeGuard)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowArithmeticTyCodeProof (roundtrip)
open NumberedWindowOriginalProbeTotalChecks (exact_FormulaTypeCoding)
open NumberedWindowInternalFreshProbeDispatchOriginalWindowTargets (sourceWindow)
open NumberedWindowInternalLiteralFiniteScalarGuardProof (finiteCodes)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralTypeMembershipProof (exact_FiniteActualTypeGuard)
open NumberedWindowInternalLiteralTypeMembershipTargets (literalMembership)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalEarlierGuardsProofV1 (exact_OpenLexicalFiniteMember)
open Paper16AccessibilityMilestoneCommonTupleStatWitnessFuelScopeProofV1
  (exact_OpenStatLowerWitnessFuelScope exact_OpenStatMarkWitnessFuelScope)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (Accepted)
open Paper16AccessibilityMilestoneWrappedJoinedSelectTypeProofV1 (exact_OpenCommonSelectChosenType)
open Paper16AccessibilityMilestoneSharedExchangeStatKnownPairTargetsV1
open Paper16AccessibilityMilestoneWrappedJoinedStatBoundedPeelReplayProofV1 (exact_OpenActualStatBoundedPeelReplay)
open Paper16AccessibilityMilestoneWrappedJoinedStatBoundedPeelReplayTargetsV3 (StatWitnessBudget)
open Paper16AccessibilityMilestoneWrappedJoinedStatBoundedTerminalSupportProofV1 (keepTwo moveEnds hopRename)
open Paper16AccessibilityMilestoneWrappedJoinedStatCountdownSyntaxProofV3 (addressRename)
open Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapProofV1 (statLambdaWrapRename)
open Paper16AccessibilityMilestoneWrappedJoinedStatMarkRunTargetsV1 (statTerminalPair)
open Paper16AccessibilityMilestoneSharedExchangeStatKnownPairReportsProofV1 (exact_OpenActualStatKnownPairReports)

attribute [local irreducible] programGraph

private theorem sameCodes (K : List Ty) : finiteCodes (sourceWindow K) = K.map encodeTy := by
  simp only [finiteCodes,sourceWindow,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro t _
  exact exact_FormulaTypeCoding t

private theorem terminalRename (Decl : Program 1) {α β : Type} (a b : OTerm α) (j : α → β) :
    (statTerminalPair Decl a b).relabel j = statTerminalPair Decl (a.relabel j) (b.relabel j) := by
  unfold statTerminalPair Accepted
  rw [show ∀ p q : Formula α, (p ⊔ q).relabel j = p.relabel j ⊔ q.relabel j from fun _ _ => rfl]
  simp only [programRename,binaryInputsRename,sucRelabel,zRelabel]

set_option Elab.async false in
set_option maxHeartbeats 850000 in
theorem exact_OpenActualStatKnownBoundedPairPath : OpenActualStatKnownBoundedPairPath := by
  intro S K F Decl DA R TV HV fallback origin leaves Hraw s Pl Tg base V Va H Pex X baseM C Q Base L U cv i Qc
    leaf old middle path decl headers typeFit mark lower B α Γ ctx q r sourceTy targetTy cap W binders leafA leafB
    goal Hbound fuel sourceBound targetBound parsed source target givenA givenB givenTerminal use
  have guards : ∀ code ∈ finiteCodes (sourceWindow K), NumberedWindowAddressAlgorithm.typeBit code = true := by
    intro code member
    rw [sameCodes K] at member
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp member
    rw [exact_ExactTypeGuard,roundtrip]
    rfl
  apply exact_OpenActualStatKnownPairReports S K F Decl DA R TV HV fallback decl headers typeFit
    B α Γ ctx q r sourceTy targetTy binders leafA leafB goal parsed source target givenA givenB givenTerminal
  intro β j Δ a b keep same endpoints scalar
  let bs := binders.relabel j
  let fa := leafA.relabel j
  let fb := leafB.relabel j
  have wrapA := renameInto givenA j Δ keep
  have wrapB := renameInto givenB j Δ keep
  rw [statLambdaWrapRename] at wrapA wrapB
  have terminal := renameInto givenTerminal j Δ keep
  rw [terminalRename] at terminal
  have parsed' := renameInto parsed j Δ keep
  simp only [unaryRename,sucRelabel,zRelabel] at parsed'
  have source' := renameInto sourceBound j Δ keep
  have target' := renameInto targetBound j Δ keep
  rw [orderRename] at source' target'
  have fuel' := renameInto fuel j Δ keep
  rw [unaryRename] at fuel'
  have grammar := (exact_OpenCommonSelectChosenType S K F Decl DA R TV HV fallback headers
    B β Δ (ctx.relabel j) (sourceTy.relabel j) (q.relabel j) endpoints.sourceWindow).2
  have finite : D B Δ (literalMembership (finiteCodes (sourceWindow K)) (sourceTy.relabel j)) := by
    rw [sameCodes K]
    exact (exact_OpenLexicalFiniteMember (K.map encodeTy) B β Δ (sourceTy.relabel j)).mp grammar
  have typed := exact_FiniteActualTypeGuard TV (finiteCodes (sourceWindow K)) typeFit guards
    B β Δ (sourceTy.relabel j) finite
  have weak := rightSuccessor (q.relabel j) (cap.relabel j) source'
  have limits : StatWitnessBudget B Δ bs (cap.relabel j) (W.relabel j) := by
    constructor
    · exact exact_OpenStatLowerWitnessFuelScope B β Δ bs fa (q.relabel j) (cap.relabel j) (W.relabel j)
        wrapA weak fuel'
    · intro γ k Ω stamp witness stay below runs
      let R := (q.relabel j).relabel k
      let cap' := (cap.relabel j).relabel k
      let W' := (W.relabel j).relabel k
      let p := bs.relabel k
      have wrap := renameInto wrapA k Ω stay
      rw [statLambdaWrapRename] at wrap
      have small := renameInto weak k Ω stay
      simp only [orderRename,sucRelabel] at small
      have budget := renameInto fuel' k Ω stay
      rw [unaryRename] at budget
      have next := rightSuccessor stamp cap' below
      have enough := rightSuccessor stamp (suc cap') next
      have fit := exact_OpenStatMarkWitnessFuelScope B γ Ω p (fa.relabel k) R stamp cap' W'
        wrap small enough budget
      have got := fit γ id Ω witness (by intro f hf; simpa only [renameIdentity] using hf)
        (by simpa only [Term.relabel_id] using runs)
      simpa only [Term.relabel_id] using got
  apply exact_OpenActualStatBoundedPeelReplay S K F Decl DA R TV HV fallback origin leaves Hraw decl headers mark lower
    B β Δ bs (ctx.relabel j) (sourceTy.relabel j) (q.relabel j) (r.relabel j) fa fb a b
    (cap.relabel j) (W.relabel j) (goal.relabel j)
    limits source' target' parsed' typed finite endpoints wrapA wrapB terminal
  intro γ k Ω count cert bound stay data
  let ren := k ∘ j
  have same' := renameInto same k Ω stay
  rw [eqnRelabel] at same'
  have aScalar := renameInto scalar k Ω stay
  simp only [unaryRename,sucRelabel,zRelabel,addressRename] at aScalar
  have moved := moveEnds Q L i (ctx.relabel j) (sourceTy.relabel j) (q.relabel j) (r.relabel j)
    a b k Ω stay endpoints
  have result := use γ ren Ω (a.relabel k) (b.relabel k) count cert bound (keepTwo keep stay)
    (by simpa only [ren,Term.relabel_relabel] using same')
    (by simpa only [ren,Term.relabel_relabel] using moved)
    (by simpa only [ren,Term.relabel_relabel] using aScalar)
    (by simpa only [Hbound,hopRename,ren,Term.relabel_relabel] using data)
  simpa only [ren,formulaRelabelComposition] using result

#print axioms exact_OpenActualStatKnownBoundedPairPath

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatKnownBoundedPairProofV1
