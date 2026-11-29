module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramTypedInstanceTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramSearchedIntroProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramApplicationBindingProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramSharedPoolProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralFiniteScalarSelfProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralFiniteCodomainProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralStrictForkRetapeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralStrictSealedWindowProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralCoveredMemoObservationsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonLambdaAcceptedChildProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseApplicationFrontendOpenFormulaProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseApplicationOutputCoreReportSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePassWindowSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramTypedInstanceProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalControlGraphSupportProof (programRename headTransport)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open ID1Completion.SourcePresentation (sourceBody)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z rawCons unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename tripleInputsRename)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePassWindowSyntaxProof (windowRename)
open NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof (graphRename)
open NumberedWindowInternalSparseApplicationFrontendOpenFormulaProof (inputsRename)
open NumberedWindowInternalSparseApplicationOutputCoreReportSyntaxProof (auxiliaryRename)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open NumberedWindowInternalSparseAddressPositiveOpenTargets (addressReport)
open NumberedWindowInternalFreshProbeParsedEmitter (addressGood rawContext rawResult rawLeast)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalOriginalFirstHopCoreProof (exact_OriginalLiteralAddressReport)
open NumberedWindowInternalLiteralAtomicAddressReportProof (renameAddress)
open NumberedWindowInternalLiteralFiniteScalarGuardProof (finiteCodes)
open NumberedWindowInternalLiteralFiniteScalarSelfProof (exact_OpenLiteralFiniteScalarSelf)
open NumberedWindowInternalLiteralFiniteCodomainProof (exact_OpenLiteralFiniteCodomain)
open NumberedWindowInternalLiteralTypeMembershipTargets (literalMembership)
open NumberedWindowInternalLiteralStrictForkRetapeProof (exact_OpenStrictMemberRetape)
open NumberedWindowInternalLiteralStrictSealedWindowProof (strictWindowTypeMove)
open NumberedWindowInternalLiteralStrictMeasuredMemoTransportProof (exact_OpenBiAuxTypeEvidence)
open NumberedWindowInternalSparseApplicationFrontendTargets (parsedApplicationInputs)
open NumberedWindowInternalLiteralEnrichedCanonicalChildProof (exact_OpenEnrichedCanonicalChild)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (exact_OpenJoinedAuxiliaryParent exact_OpenJoinedAuxiliaryWindow)
open NumberedWindowInternalLiteralCoveredMemoObservationsProof (exact_OpenCoveredMemoObservations)
open NumberedWindowInternalLiteralLeastOnCoverageProof (exact_OpenLeastOnFromCoverage)
open NumberedWindowInternalLiteralLeastOnMembersProof (leastOnRename)
open NumberedWindowInternalLiteralLeastOnFixedPointProof (casesLeastOn)
open NumberedWindowInternalLiteralSingletonLambdaAcceptedChildProof (rawLambdaTermRename)
open NumberedWindowInternalLiteralBetaLeafOpenProof (rawLambdaTerm)
open NumberedWindowInternalLiteralInheritedApplicationProof (exact_OriginalApplicationAcceptedGraph)
open Paper16AccessibilityMilestoneTypedRowsTargetsV2 (windowApp)
open Paper16AccessibilityMilestoneBetaTargetProgramSharedPoolProofV1 (exact_JoinedMemoKeepsCover)
open Paper16AccessibilityMilestoneBetaTargetProgramApplicationBindingProofV1
  (exact_AcceptedApplicationAtParsed exact_ApplicationAddressFromAcceptance exact_ParsedBetaOperandReports)
open Paper16AccessibilityMilestoneBetaTargetProgramSearchedIntroProofV2 (exact_SearchedRawBetaIntro)
open Paper16AccessibilityMilestoneBetaTargetProgramTypedInstanceTargetsV1

attribute [local irreducible] programGraph

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem addressFromEq (t ctx ty k : OTerm α)
    (identified : D B Γ (eqn t (addressTerm ctx ty k))) :
    D B Γ (addressReport t ctx ty k) := by
  let code := addressTerm ctx ty k
  obtain ⟨row⟩ := exact_OriginalLiteralAddressReport (B := B) (Γ := Γ) ctx ty k
  let facts := Derivation.conjunctionRight row
  let latter := Derivation.conjunctionRight facts
  let same := identified.map symm
  obtain ⟨tag⟩ := headTransport addressGood (suc z) code t Fin.elim0 same ⟨Derivation.conjunctionLeft row⟩
  obtain ⟨scope⟩ := headTransport rawContext ctx code t Fin.elim0 same ⟨Derivation.conjunctionLeft facts⟩
  obtain ⟨result⟩ := headTransport rawResult ty code t Fin.elim0 same ⟨Derivation.conjunctionLeft latter⟩
  obtain ⟨index⟩ := headTransport rawLeast k code t Fin.elim0 same ⟨Derivation.conjunctionRight latter⟩
  exact ⟨Derivation.conjunctionIntroduction tag
    (Derivation.conjunctionIntroduction scope (Derivation.conjunctionIntroduction result index))⟩

set_option maxHeartbeats 850000 in
theorem exact_TypedSingletonTargetAtApplication : TypedSingletonTargetAtApplication := by
  intro S K W A s X base U T V baseM leaves other Tg Va C Q Base E L₀ rawEq leastEq scalarEq
    endpoints stable selected ranks closed c α Γ x u t ctx result dom cod fn arg body r goal app parsed
    scalarX scalarU lambda single rWindow finish
  let B := sourceBody A.presentation c
  let q := auxiliaryTerm dom cod fn arg
  have operands := exact_ParsedBetaOperandReports B α Γ x u ctx result dom cod fn arg parsed
  rw [scalarEq] at scalarX scalarU
  obtain ⟨ctxOK,_,fnAtResult,_,resultMem⟩ := exact_OpenLiteralFiniteScalarSelf
    A.contextGuard A.typeGuard Q A.least (finiteCodes W) x ctx result fn operands.functionAddress scalarX
  obtain ⟨_,_,argWindow,_,domMem⟩ := exact_OpenLiteralFiniteScalarSelf
    A.contextGuard A.typeGuard Q A.least (finiteCodes W) u ctx dom arg operands.argumentAddress scalarU
  have fnWindow := strictWindowTypeMove Q ctx result (rawCons dom cod) fn operands.functionType fnAtResult
  have arrowMem := exact_OpenStrictMemberRetape (finiteCodes W) result (rawCons dom cod) operands.functionType resultMem
  have codMem := exact_OpenLiteralFiniteCodomain W closed dom cod arrowMem
  obtain ⟨codBit,typeOK⟩ := ranks B α Γ cod codMem
  have evidence := exact_OpenBiAuxTypeEvidence s T A.typeGuard dom cod (ranks B α Γ dom domMem).1 codBit
  obtain ⟨qWindow,qSyntax⟩ := exact_OpenJoinedAuxiliaryParent s base Tg V A.typeGuard baseM
    ctx dom cod fn arg evidence fnWindow argWindow
  have rMemo := ((exact_OpenJoinedAuxiliaryWindow s base Tg V A.typeGuard baseM ctx cod r).1 rWindow).2
  obtain ⟨obs⟩ := exact_OpenCoveredMemoObservations C s base Tg Va ctx cod r rMemo
  have rSyntax : D B Γ (unary Va (suc z) r) := ⟨Derivation.conjunctionRight obs⟩
  have minimum := exact_OpenLeastOnFromCoverage C E s ctx cod r ⟨Derivation.conjunctionLeft obs⟩
  have accepted : D B Γ (programGraph (windowApp A) (suc z) ![x,u,t]) := by
    rw [← exact_OriginalApplicationAcceptedGraph]
    exact app
  apply casesLeastOn C E s ctx cod r goal minimum
  intro β j Δ after keep least
  have acceptedAt := renameInto accepted j Δ keep
  simp only [programRename,tripleInputsRename,sucRelabel,zRelabel] at acceptedAt
  have parsedAt := renameInto parsed j Δ keep
  rw [inputsRename] at parsedAt
  apply exact_AcceptedApplicationAtParsed A.scalar A.least B β Δ
    (x.relabel j) (u.relabel j) (t.relabel j) (ctx.relabel j) (result.relabel j)
    (dom.relabel j) (cod.relabel j) (fn.relabel j) (arg.relabel j)
    (goal.relabel j) parsedAt acceptedAt
  intro γ n Θ before stay parent emitted
  let m := n ∘ j
  let x' := x.relabel m
  let u' := u.relabel m
  let t' := t.relabel m
  let ctx' := ctx.relabel m
  let dom' := dom.relabel m
  let cod' := cod.relabel m
  let fn' := fn.relabel m
  let arg' := arg.relabel m
  let body' := body.relabel m
  let r' := r.relabel m
  let after' := after.relabel n
  let w := addressTerm ctx' cod' after'
  have saved (φ : Formula α) (mem : φ ∈ Γ) : φ.relabel m ∈ Θ := by
    simpa only [m,formulaRelabelComposition] using stay _ (keep φ mem)
  have canonical := renameInto least n Θ stay
  simp only [leastOnRename,Term.relabel_relabel] at canonical
  have source : D B Θ (addressReport t' ctx' cod' before) :=
    addressFromEq t' ctx' cod' before (by simpa only [t',ctx',cod',m,Term.relabel_relabel] using emitted)
  have target := exact_OriginalLiteralAddressReport (B := B) (Γ := Θ) ctx' cod' after'
  have ctxValid := renameInto ctxOK m Θ saved
  have codValid := renameInto typeOK m Θ saved
  simp only [unaryRename,sucRelabel,zRelabel] at ctxValid codValid
  have finite := renameInto codMem m Θ saved
  simp only [literalMembership,graphRename,numeralRename] at finite
  have resultWindow := renameInto rWindow m Θ saved
  rw [windowRename] at resultWindow
  have yScalar := exact_OpenEnrichedCanonicalChild A.contextGuard A.typeGuard C Q E s (finiteCodes W)
    ctx' cod' r' after' endpoints stable ctxValid codValid finite resultWindow canonical
  have targetScalar : D B Θ (unary A.scalar (suc z) w) := by
    rw [scalarEq,leastEq]
    exact yScalar
  have rClass := selected B γ Θ ctx' cod' r' after' canonical
  rw [← leastEq] at rClass
  have qReady := renameInto qWindow m Θ saved
  rw [windowRename,auxiliaryRename] at qReady
  obtain ⟨qStrict,qOld⟩ := (exact_OpenJoinedAuxiliaryWindow s base Tg V A.typeGuard baseM ctx' cod'
    (auxiliaryTerm dom' cod' fn' arg')).1 qReady
  obtain ⟨rStrict,rOld⟩ := (exact_OpenJoinedAuxiliaryWindow s base Tg V A.typeGuard baseM ctx' cod' r').1 resultWindow
  have syntaxQ := renameInto qSyntax m Θ saved
  simp only [unaryRename,sucRelabel,zRelabel,auxiliaryRename] at syntaxQ
  have syntaxR := renameInto rSyntax m Θ saved
  simp only [unaryRename,sucRelabel,zRelabel] at syntaxR
  have function := renameInto lambda m Θ saved
  rw [eqnRelabel,rawLambdaTermRename] at function
  have installedRun := renameInto single m Θ saved
  simp only [programRename,binaryInputsRename,sucRelabel] at installedRun
  have appHere := renameInto accepted m Θ saved
  simp only [programRename,tripleInputsRename,sucRelabel,zRelabel] at appHere
  have parseHere := renameInto parsed m Θ saved
  rw [inputsRename] at parseHere
  have tComputed := exact_ApplicationAddressFromAcceptance A.scalar A.least B γ Θ x' u' t' w appHere
  have cover := exact_JoinedMemoKeepsCover s X base Tg V A.typeGuard baseM
  have targetRun := exact_SearchedRawBetaIntro S K W A s C Base U base base leaves other Tg Va Tg
    rawEq leastEq cover c γ Θ x' u' t' w ctx' (result.relabel m) dom' cod' fn' arg' fn' arg' body' r' before after'
    parseHere tComputed appHere source target targetScalar ctxValid codValid function installedRun
    syntaxQ syntaxR qOld rOld qStrict rStrict
    (by simpa only [m,ctx',dom',cod',fn',arg',Term.relabel_relabel] using parent)
    (by simpa only [m,ctx',dom',cod',fn',arg',Term.relabel_relabel] using parent) rClass
  have result := finish γ m Θ w saved targetRun
  simpa only [m,formulaRelabelComposition] using result

#print axioms exact_TypedSingletonTargetAtApplication

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramTypedInstanceProofV1

