module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatKnownPairTargetsV1
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticAddressAlgorithmChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticTyCodeProof
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowOriginalProbeTotalChecks
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalEarlierGuardsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeJoinedLeastProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectTypeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatCountdownSyntaxProofV3
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatSelectedProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatTypeAgreementProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralOpenMatchedReportProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypeMembershipProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePassWindowSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatKnownPairReportsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel suc z sucRelabel zRelabel)
open NumberedWindowArithmeticAddressAlgorithmChecks (exact_ExactTypeGuard)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowArithmeticTyCodeProof (roundtrip)
open NumberedWindowOriginalProbeTotalChecks (exact_FormulaTypeCoding)
open NumberedWindowInternalFreshProbeDispatchOriginalWindowTargets (sourceWindow)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralFiniteScalarGuardProof (finiteCodes)
open NumberedWindowInternalLiteralOpenMatchedReportProof (membershipRename)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralTypeMembershipProof (exact_FiniteActualTypeGuard)
open NumberedWindowInternalLiteralTypeMembershipTargets (literalMembership)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparsePassWindowSyntaxProof (windowRename)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseScalarEdge (windowTape)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalEarlierGuardsProofV1 (exact_OpenLexicalFiniteMember)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneSharedExchangeStatKnownPairTargetsV1
open Paper16AccessibilityMilestoneStructuralStackExchangeJoinedLeastProofV1 (exact_JoinedStructuralLeastLaws)
open Paper16AccessibilityMilestoneWrappedJoinedSelectTypeProofV1 (exact_OpenCommonSelectChosenType)
open Paper16AccessibilityMilestoneWrappedJoinedStatCountdownSyntaxProofV3 (addressRename)
open Paper16AccessibilityMilestoneWrappedJoinedStatLabelStepTargetsV1 (StatStepEndpoints)
open Paper16AccessibilityMilestoneWrappedJoinedStatSelectedProofV1 (exact_OpenStatSelectedEndpoint)
open Paper16AccessibilityMilestoneWrappedJoinedStatTypeAgreementProofV1 (exact_OpenStatTerminalTypeAgreement)

attribute [local irreducible] programGraph

private theorem sameCodes (K : List Ty) : finiteCodes (sourceWindow K) = K.map encodeTy := by
  simp only [finiteCodes,sourceWindow,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro t _
  exact exact_FormulaTypeCoding t

set_option Elab.async false in
set_option maxHeartbeats 620000 in
theorem exact_OpenActualStatKnownPairReports : OpenActualStatKnownPairReports := by
  intro S K F Decl DA R TV HV fallback s Pl Tg base V Va H Pex X baseM C Q Base L cv i
    decl headers typeFit B α Γ ctx q r sourceTy targetTy binders leafA leafB goal parsed source target
    wrapA wrapB terminal use
  have guards : ∀ code ∈ finiteCodes (sourceWindow K), NumberedWindowAddressAlgorithm.typeBit code = true := by
    intro code member
    rw [sameCodes K] at member
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp member
    rw [exact_ExactTypeGuard,roundtrip]
    rfl
  obtain ⟨_,ends,stable,reports⟩ := exact_JoinedStructuralLeastLaws s Pex base Tg V TV fallback
  obtain ⟨readT,member⟩ := exact_OpenCommonSelectChosenType S K F Decl DA R TV HV fallback
    headers B α Γ ctx sourceTy q source
  have readU := (exact_OpenCommonSelectChosenType S K F Decl DA R TV HV fallback
    headers B α Γ ctx targetTy r target).1
  have same : D B Γ (eqn sourceTy targetTy) :=
    exact_OpenStatTerminalTypeAgreement F Decl B α Γ binders q r leafA leafB sourceTy targetTy
      terminal wrapA wrapB readT readU
  have target' : D B Γ (windowAt Q ctx sourceTy r) := by
    unfold windowAt windowTape
    exact inputsTransport Q (suc z) ![ctx,targetTy,r] ![ctx,sourceTy,r]
      (fun m => Fin.cases ⟨refl ctx⟩ (Fin.cases (same.map symm)
        (Fin.cases ⟨refl r⟩ (fun e => Fin.elim0 e))) m) target
  have listed : D B Γ (literalMembership (finiteCodes (sourceWindow K)) sourceTy) := by
    rw [sameCodes K]
    exact (exact_OpenLexicalFiniteMember (K.map encodeTy) B α Γ sourceTy).mp member
  have typed := exact_FiniteActualTypeGuard TV (finiteCodes (sourceWindow K)) typeFit guards B α Γ sourceTy listed
  apply exact_OpenStatSelectedEndpoint s base Tg V TV baseM cv Base (finiteCodes (sourceWindow K))
    ends stable reports B α Γ ctx sourceTy q goal parsed typed listed source
  intro β j Δ a keep leastA scalarA
  have pc := renameInto parsed j Δ keep
  have tc := renameInto typed j Δ keep
  simp only [unaryRename,sucRelabel,zRelabel] at pc tc
  have finite := renameInto listed j Δ keep
  rw [membershipRename] at finite
  have known := renameInto target' j Δ keep
  rw [windowRename] at known
  apply exact_OpenStatSelectedEndpoint s base Tg V TV baseM cv Base (finiteCodes (sourceWindow K))
    ends stable reports B β Δ (ctx.relabel j) (sourceTy.relabel j) (r.relabel j) (goal.relabel j) pc tc finite known
  intro γ k Θ b stay leastB scalarB
  let ren := k ∘ j
  have all (φ : Formula α) (mem : φ ∈ Γ) : φ.relabel ren ∈ Θ := by
    simpa only [ren,formulaRelabelComposition] using stay _ (keep φ mem)
  have x := renameInto source ren Θ all
  rw [windowRename] at x
  have y := renameInto target' ren Θ all
  rw [windowRename] at y
  have before := renameInto leastA k Θ stay
  simp only [programRename,tripleInputsRename,sucRelabel,Term.relabel_relabel] at before
  have sa := renameInto scalarA k Θ stay
  simp only [unaryRename,sucRelabel,zRelabel,addressRename,Term.relabel_relabel] at sa
  have observed : StatStepEndpoints Q L i B Θ (ctx.relabel ren) (sourceTy.relabel ren)
      (q.relabel ren) (r.relabel ren) (a.relabel k) b :=
    ⟨x,y,before,by simpa only [ren,Term.relabel_relabel] using leastB,
      by simpa only [ren,Term.relabel_relabel] using scalarB⟩
  have aligned := renameInto same ren Θ all
  rw [eqnRelabel] at aligned
  rw [formulaRelabelComposition]
  exact use γ ren Θ (a.relabel k) b all aligned observed sa

#print axioms exact_OpenActualStatKnownPairReports

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatKnownPairReportsProofV1
