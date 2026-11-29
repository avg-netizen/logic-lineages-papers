module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramCanonicalTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLeafProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramRawIntroProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramIntroProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramTapeProofV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralApplicationRebuildProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralInheritedApplicationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAddressedChildHopProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralCarrierChildHopProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseApplicationOutputCoreEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseAddressPositiveOpenTapeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenCellProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestCompositionProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramCanonicalProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue headTransport)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalEqualityTestCompositionProof (equalitySelf)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionAccept)
open ID1Completion.SourcePresentation (sourceBody)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowComputabilityFormulaTargets (accepts)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalLiteralAuxRootLeaf (lambdaHeader functionLambdaHeader)
open NumberedWindowInternalLiteralAuxFallback (sourceIsAux)
open NumberedWindowInternalFreshProbeParsedEmitter (rawContext rawDomain rawCodomain rawLeast)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z unary hopCodeTerm)
open NumberedWindowInternalSparsePathEnvelope (field)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell)
open NumberedWindowInternalSparseFieldCell (cellGood cellHead)
open NumberedWindowInternalSparsePathAdvanceTargets (actualCalls)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot termShape)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof (termReports onTape)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open NumberedWindowInternalSparseApplicationFrontendTargets (parsedApplicationInputs)
open NumberedWindowInternalSparseApplicationOutputCore (seed)
open NumberedWindowInternalSparseApplicationOutputCoreEmitterProof (seedGraph objectTape)
open NumberedWindowInternalSparseAddressPositiveOpenTapeProof (slotIntro)
open NumberedWindowGuardedGraphTargets (atSlot)
open NumberedWindowInternalSparseAddressPositiveOpenTargets (addressReport)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalOriginalFirstHopCoreProof (exact_OriginalLiteralAddressReport)
open NumberedWindowInternalLiteralAddressedChildHopProof (exact_OpenOneHopFromLeastTapes)
open NumberedWindowInternalLiteralCarrierChildHopProof (exact_OpenRawWithTargetIntro)
open NumberedWindowInternalLiteralInheritedApplicationProof (exact_OriginalApplicationAcceptedGraph)
open NumberedWindowInternalLiteralApplicationRebuildProof
  (exact_OpenApplicationParsedFromReports exact_OpenLiteralApplicationFromReportedLeast)
open NumberedWindowInternalLiteralBetaLeafOpenProof (rawLambdaTerm)
open NumberedWindowInternalLiteralHopCarrier (rawWithTarget)
open Paper16AccessibilityMilestoneTypedRowsTargetsV2 (windowApp windowHop)
open Paper16AccessibilityMilestoneBetaTargetProgramTargetsV3 (applicationTape applicationSeed betaCertificate)
open Paper16AccessibilityMilestoneBetaTargetProgramRootTargetsV2 (betaPayload)
open Paper16AccessibilityMilestoneBetaTargetProgramLeafProofV1
  (exact_CanonicalRawInstance exact_CanonicalBetaLeaf)
open Paper16AccessibilityMilestoneBetaTargetProgramRawIntroProofV1 (exact_BetaRawRootIntro)
open Paper16AccessibilityMilestoneBetaTargetProgramTapeProofV2 (exact_BetaTargetCertificateTape)
open Paper16AccessibilityMilestoneBetaTargetProgramIntroProofV1 (exact_BetaTargetIntro)
open Paper16AccessibilityMilestoneBetaTargetProgramCanonicalTargetsV1

attribute [local irreducible] programGraph

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem seedAtParsed (x u w ctx result dom cod fn arg : OTerm α)
    (parsed : D B Γ (parsedApplicationInputs x u ctx result dom cod fn arg)) :
    D B Γ (programGraph applicationSeed (auxiliaryTerm dom cod fn arg) ![x,u,w]) := by
  let xs : Fin 3 → OTerm α := ![x,u,w]
  obtain ⟨input⟩ := parsed
  let fields := Derivation.conjunctionRight (Derivation.conjunctionRight
    (Derivation.conjunctionRight input))
  let f := Derivation.conjunctionLeft fields
  let uRow := Derivation.conjunctionLeft (Derivation.conjunctionRight fields)
  let fnType := Derivation.conjunctionLeft (Derivation.conjunctionRight
    (Derivation.conjunctionRight fields))
  have ctxAt : D B Γ (programGraph (atSlot rawContext 0) ctx xs) :=
    slotIntro rawContext 0 ctx xs ⟨Derivation.conjunctionLeft f⟩
  have domAt : D B Γ (programGraph (atSlot rawDomain 0) dom xs) :=
    slotIntro rawDomain 0 dom xs ⟨Derivation.conjunctionLeft fnType⟩
  have codAt : D B Γ (programGraph (atSlot rawCodomain 0) cod xs) :=
    slotIntro rawCodomain 0 cod xs ⟨Derivation.conjunctionRight fnType⟩
  have fnAt : D B Γ (programGraph (atSlot rawLeast 0) fn xs) :=
    slotIntro rawLeast 0 fn xs ⟨Derivation.conjunctionRight (Derivation.conjunctionRight f)⟩
  have argAt : D B Γ (programGraph (atSlot rawLeast 1) arg xs) :=
    slotIntro rawLeast 1 arg xs ⟨Derivation.conjunctionRight (Derivation.conjunctionRight uRow)⟩
  apply compositionValue seed applicationTape (auxiliaryTerm dom cod fn arg) xs
    (objectTape ctx dom cod fn arg w) (seedGraph ctx dom cod fn arg w)
  intro i
  exact Fin.cases ctxAt (Fin.cases domAt (Fin.cases codAt (Fin.cases fnAt
    (Fin.cases argAt (Fin.cases (projectionValue 2 xs) (fun k => Fin.elim0 k)))))) i

private theorem canonicalFunctionHead (dom cod fn arg body out : OTerm α)
    (shape : D B Γ (eqn fn (rawLambdaTerm dom body))) :
    D B Γ (bit sourceIsAux ![auxiliaryTerm dom cod fn arg,betaPayload,out]) ∧
    D B Γ (bit functionLambdaHeader ![auxiliaryTerm dom cod fn arg,betaPayload,out]) := by
  let lam := rawLambdaTerm dom body
  let xs : Fin 3 → OTerm α := ![auxiliaryTerm dom cod fn arg,betaPayload,out]
  obtain ⟨cell⟩ := canonicalCell (body := B) (Γ := Γ) (numeral 2 : OTerm α) (packedBody [dom,body])
  let compare : Program 1 := .composition equalityTest ![cellHead,literal 1 2]
  have eqTag : D B Γ (unary compare (suc z) lam) := by
    apply compositionValue equalityTest ![cellHead,literal 1 2] (suc z)
      ![lam] ![numeral 2,numeral 2] (equalitySelf (numeral 2))
    intro i
    exact Fin.cases (⟨Derivation.conjunctionLeft (Derivation.conjunctionRight cell)⟩ :
      D B Γ (unary cellHead (numeral 2) lam))
      (Fin.cases (literalGraph 2 ![lam]) (fun k => Fin.elim0 k)) i
  have header : D B Γ (unary lambdaHeader (suc z) lam) :=
    conjunctionAccept cellGood compare ![lam] ⟨Derivation.conjunctionLeft cell⟩ eqTag
  have accepted := headTransport lambdaHeader (suc z) lam fn Fin.elim0 (shape.map symm) header
  obtain ⟨aux,fields⟩ := termReports (body := B) (Γ := Γ) dom cod fn arg
  refine ⟨onTape termShape 0 (suc z) xs aux,?_⟩
  apply compositionValue lambdaHeader ![frameSlot 2 0] (suc z) xs ![fn] accepted
  intro i
  obtain rfl := Fin.eq_zero i
  exact onTape (field 2) 0 fn xs fields.2.2.1

theorem exact_CanonicalBetaTarget : CanonicalBetaTarget := by
  intro S K W A s C U rawBase base leaves other rawT V T leaf Z old rawEq
    c α Γ x u ctx dom cod fn arg body r before after q w
    addrX addrU scalarX scalarU scalarW contextOK typeOK lambda singleton
    qSyntax rSyntax qOld rOld qStrict rStrict leastQ leastR
  let B := sourceBody A.presentation c
  let t := addressTerm ctx cod before
  let wit : OTerm α := rootWitnessTerm betaPayload
  let hd := hopCodeTerm after q wit r
  let R := rawWithTarget A.scalar A.contextGuard A.typeGuard A.raw A.least
  have parsed := exact_OpenApplicationParsedFromReports x u ctx dom cod fn arg addrX addrU
  have app : D B Γ (accepts (windowApp A) x u t) := by
    rw [exact_OriginalApplicationAcceptedGraph]
    exact exact_OpenLiteralApplicationFromReportedLeast A.scalar A.least x u t ctx dom cod fn arg before
      addrX addrU scalarX scalarU leastQ ⟨refl t⟩
  have dest : D B Γ (addressReport w ctx cod after) := exact_OriginalLiteralAddressReport ctx cod after
  have selected := seedAtParsed x u w ctx _ dom cod fn arg parsed
  have run := exact_CanonicalRawInstance U B α Γ x u w dom cod fn arg dom body r
    selected lambda singleton
  have tape : D B Γ (programGraph (betaCertificate U) hd ![x,u,w]) :=
    exact_BetaTargetCertificateTape U B α Γ x u w ctx _ dom cod fn arg ctx cod after r parsed dest run
  have beta := exact_CanonicalBetaLeaf V U leaves B α Γ dom cod fn arg body r
    qSyntax rSyntax lambda singleton
  obtain ⟨aux,header⟩ := canonicalFunctionHead dom cod fn arg body r lambda
  have original := exact_BetaRawRootIntro C s rawBase base leaf other rawT V T B α Γ ctx cod q r
    aux beta header qSyntax rSyntax qOld rOld qStrict rStrict
  rw [← rawEq] at original
  have guarded : D B Γ (programGraph R (suc z) ![ctx,cod,q,wit,r]) :=
    exact_OpenRawWithTargetIntro A.scalar A.contextGuard A.typeGuard A.raw A.least
      ctx cod q wit r after contextOK typeOK leastR original scalarW
  obtain ⟨checked⟩ := guarded
  obtain ⟨atSource⟩ := leastQ
  obtain ⟨atTarget⟩ := leastR
  have calls : D B Γ (actualCalls R A.least ctx cod before after q wit r) :=
    ⟨Derivation.conjunctionIntroduction checked (Derivation.conjunctionIntroduction atSource atTarget)⟩
  have hop := exact_OpenOneHopFromLeastTapes A.contextGuard A.typeGuard R A.least
    ctx cod before after q wit r contextOK typeOK calls
  exact exact_BetaTargetIntro A U c α Γ x u w t hd app tape hop

#print axioms exact_CanonicalBetaTarget

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramCanonicalProofV1
