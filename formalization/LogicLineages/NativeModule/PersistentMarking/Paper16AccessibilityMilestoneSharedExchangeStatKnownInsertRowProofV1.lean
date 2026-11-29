module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatKnownInsertRowTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalEarlierGuardsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatDirectFieldBoundsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectMemberProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectTypeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatChildAddressProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatKnownFuelledPairProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatTypeCapProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicApplicationShapeObjectControlProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalPairingOrderArithmeticProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSquareRootArithmeticSupportProof

/-! Adapter preserves the original inserted row construction. See target map. Both selected endpoints and the new exact
bounded row use the original statChildPath in the same fiber. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatKnownInsertRowProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalControlGraphSupportProof (programRename valueUnique)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalOriginalOrderSyntaxProof (orderRename)
open ID1Completion.InternalOriginalPairingOrderArithmeticProof (weakStrictTrans)
open ID1Completion.InternalSquareRootArithmeticSupportProof (orderLeft rightSuccessor)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowComputabilityFormulaTargets (accepts)
open NumberedWindowInternalAtomicApplicationShapeObjectControlProof (acceptsGraph)
open NumberedWindowInternalFreshProbeEmitterObjectTargets (consTerm)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof (graphRename)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalEarlierGuardsProofV1 (exact_OpenLexicalFiniteMember)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneCommonTupleStatDirectFieldBoundsProofV1
  (exact_OpenStatAddressCapBound exact_OpenStatInsertedCapBound)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (childAddress)
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (guardedChildLeast)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatWitnessFuelTargetsV1 (statTypeCap)
open Paper16AccessibilityMilestoneRawDepthChildProofV1 (exact_FilteredLeastRawBound)
open Paper16AccessibilityMilestoneWrappedJoinedSelectMemberProofV1 (exact_OpenAddressSlotsKeepsMember)
open Paper16AccessibilityMilestoneWrappedJoinedSelectTypeProofV1 (exact_OpenCommonSelectChosenType)
open Paper16AccessibilityMilestoneWrappedJoinedStatChildAddressProofV1 (exact_OpenStatChildAddress)
open Paper16AccessibilityMilestoneSharedExchangeStatKnownFuelledPairProofV1 (exact_OpenActualStatKnownFuelledPair)
open Paper16AccessibilityMilestoneSharedExchangeStatKnownInsertRowTargetsV2
open Paper16AccessibilityMilestoneWrappedJoinedStatTypeCapProofV1 (exact_OpenStatTypeCap)

attribute [local irreducible] programGraph

set_option maxHeartbeats 1050000 in
theorem exact_OpenActualStatKnownInsertRow : OpenActualStatKnownInsertRow := by
  intro S K F Decl DA R TV HV fallback origin leaves Hraw s Pl Tg base V Va H Pex X baseM C Q Base L U cv i Qc
    leaf old middle path decl headers typeFit mark lower B α Γ ctx q r sourceTy targetTy cap W fuel removed removedKeys key
    binders leafA leafB goal wrapFuel pathFuel rawQ rawR parsed source target wrapQ wrapR terminal removedMember map picked use
  apply exact_OpenActualStatKnownFuelledPair S K F Decl DA R TV HV fallback origin leaves Hraw decl headers typeFit mark lower
    B α Γ ctx q r sourceTy targetTy cap W fuel binders leafA leafB goal wrapFuel pathFuel rawQ rawR parsed
    source target wrapQ wrapR terminal
  intro β j Δ a b cert keep _ endpoints _ accepted certBound
  let c := ctx.relabel j
  let t := sourceTy.relabel j
  let targetRaw := r.relabel j
  let sourceRaw := q.relabel j
  let C' := cap.relabel j
  let T : OTerm β := numeral (statTypeCap K)
  let P := guardedChildLeast Q L
  let types := K.map encodeTy
  let dom := addressTerm c t a
  let dst := addressTerm c t b
  let value := pairTerm (numeral 3) (consTerm c (consTerm t (consTerm a z)))
  have domShape : dom = suc value := rfl
  have grammar := (exact_OpenCommonSelectChosenType S K F Decl DA R TV HV fallback headers
    B β Δ c t sourceRaw endpoints.sourceWindow).2
  have member := (exact_OpenLexicalFiniteMember types B β Δ t).mp grammar
  have addressesQ := exact_OpenStatChildAddress S K F Decl DA R TV HV fallback L decl headers
    types B β Δ c t sourceRaw a member endpoints.sourceWindow endpoints.sourceLeast
  have addressesR := exact_OpenStatChildAddress S K F Decl DA R TV HV fallback L decl headers
    types B β Δ c t targetRaw b member endpoints.targetWindow endpoints.targetLeast
  have stored := renameInto picked j Δ keep
  simp only [programRename,binaryInputsRename,sucRelabel] at stored
  have same := valueUnique (childAddress P types) dst (suc (key.relabel j)) ![c,targetRaw] addressesR stored
  have sourceMem := renameInto removedMember j Δ keep
  rw [graphRename] at sourceMem
  have mapped := renameInto map j Δ keep
  simp only [programRename,binaryInputsRename] at mapped
  have domRead : D B Δ (memberGraph (removedKeys.relabel j) dom) := by
    have chosen : D B Δ (programGraph (childAddress P types) dom ![c,sourceRaw]) := addressesQ
    rw [domShape] at chosen ⊢
    exact exact_OpenAddressSlotsKeepsMember P types B β Δ (removed.relabel j) c sourceRaw value
      (removedKeys.relabel j) sourceMem chosen mapped
  have attached : D B Δ (accepts path dom cert (suc (key.relabel j))) := by
    rw [acceptsGraph] at accepted ⊢
    exact inputsTransport path (suc z) ![dom,cert,dst] ![dom,cert,suc (key.relabel j)]
      (fun k => Fin.cases ⟨refl dom⟩ (Fin.cases ⟨refl cert⟩ (Fin.cases same (fun l => Fin.elim0 l))) k) accepted
  have qa := renameInto rawQ j Δ keep
  have rb := renameInto rawR j Δ keep
  rw [orderRename] at qa rb
  have capA := weakStrictTrans a sourceRaw C' (exact_FilteredLeastRawBound C Base s B β Δ c t sourceRaw a endpoints.sourceLeast) qa
  have capB := weakStrictTrans b targetRaw C' (exact_FilteredLeastRawBound C Base s B β Δ c t targetRaw b endpoints.targetLeast) rb
  have tyCap := exact_OpenStatTypeCap K B β Δ t member
  have addrA := exact_OpenStatAddressCapBound B β Δ c t a C' T tyCap (rightSuccessor a C' capA)
  have addrB := exact_OpenStatAddressCapBound B β Δ c t b C' T tyCap (rightSuccessor b C' capB)
  obtain ⟨recode⟩ := same
  obtain ⟨bounded⟩ := addrB
  have dstBound := (show D B Δ _ from ⟨orderLeft _ recode bounded⟩)
  have row := exact_OpenStatInsertedCapBound B β Δ c C' T (fuel.relabel j) (suc (key.relabel j)) dom cert
    dstBound addrA (rightSuccessor cert (fuel.relabel j) certBound)
  exact use β j Δ dom cert keep domRead attached row

#print axioms exact_OpenActualStatKnownInsertRow

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatKnownInsertRowProofV1
