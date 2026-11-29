module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramTapeTargetsV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseApplicationOutputCoreEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseAddressPositiveOpenTapeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairGraphProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.PersistentMarking.NumberedWindowGuardedGraphTargets

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramTapeProofV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators
open ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue)
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePair (fieldCons)
open NumberedWindowInternalSparsePairGraphProof (consGraph)
open NumberedWindowInternalSparsePathEnvelopeTargets (z rawCons edgeCodeTerm)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open NumberedWindowInternalSparseApplicationFrontendTargets (parsedApplicationInputs)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressReports arrowReports)
open NumberedWindowInternalFreshProbeParsedEmitter (rawContext rawDomain rawCodomain rawLeast)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalSparseAddressPositiveOpenTapeProof (slotIntro)
open NumberedWindowGuardedGraphTargets (atSlot)
open NumberedWindowInternalSparseApplicationOutputCore (seed)
open NumberedWindowInternalSparseApplicationOutputCoreEmitterProof (seedGraph objectTape)
open Paper16AccessibilityMilestoneBetaTargetProgramTargetsV3
  (applicationTape applicationSeed rawInstance rawBetaWitness betaCertificate)
open Paper16AccessibilityMilestoneBetaTargetProgramRootTargetsV2 (betaPayload)
open Paper16AccessibilityMilestoneBetaTargetProgramTapeTargetsV2

attribute [local irreducible] programGraph

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem consAt (p q : Program 3) (a b : OTerm α) (xs : Fin 3 → OTerm α)
    (ha : D B Γ (programGraph p a xs)) (hb : D B Γ (programGraph q b xs)) :
    D B Γ (programGraph (consOf p q) (rawCons a b) xs) := by
  unfold consOf
  apply compositionValue fieldCons (Fin.cons p (Fin.cons q Fin.elim0))
    (rawCons a b) xs ![a,b] (consGraph a b)
  intro v
  exact Fin.cases ha (Fin.cases hb (fun i => Fin.elim0 i)) v

theorem exact_BetaTargetCertificateTape : BetaTargetCertificateTape := by
  intro U B α Γ x u w ctx result dom cod fn arg sc st after r parsed target instanceRun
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
  let q := auxiliaryTerm dom cod fn arg
  have seedAt : D B Γ (programGraph applicationSeed q xs) := by
    apply compositionValue seed applicationTape q xs (objectTape ctx dom cod fn arg w)
      (seedGraph ctx dom cod fn arg w)
    intro v
    exact Fin.cases ctxAt (Fin.cases domAt (Fin.cases codAt (Fin.cases fnAt
      (Fin.cases argAt (Fin.cases (projectionValue 2 xs) (fun i => Fin.elim0 i)))))) v
  obtain ⟨addr⟩ := target
  have afterAt : D B Γ (programGraph (atSlot rawLeast 2) after xs) :=
    slotIntro rawLeast 2 after xs ⟨Derivation.conjunctionRight (Derivation.conjunctionRight
      (Derivation.conjunctionRight addr))⟩
  let nilCode := constantZero 3
  have nilAt : D B Γ (programGraph nilCode z xs) := constantZeroValue xs
  let payload := consOf (literal 3 6) nilCode
  have payloadAt : D B Γ (programGraph payload betaPayload xs) :=
    consAt (literal 3 6) nilCode (numeral 6) z xs (literalGraph 6 xs) nilAt
  have wrappedAt := consAt payload nilCode (betaPayload : OTerm α) z xs payloadAt nilAt
  have witnessAt : D B Γ (programGraph rawBetaWitness (rootWitnessTerm betaPayload) xs) :=
    consAt nilCode (consOf payload nilCode) z (rawCons betaPayload z) xs nilAt wrappedAt
  let edgeTail := consOf rawBetaWitness nilCode
  let edgeResult := consOf (rawInstance U) edgeTail
  let edgeSource := consOf applicationSeed edgeResult
  let edge := consOf (literal 3 1) edgeSource
  let witness : OTerm α := rootWitnessTerm betaPayload
  have tailAt := consAt rawBetaWitness nilCode witness z xs witnessAt nilAt
  have edgeResultAt := consAt (rawInstance U) edgeTail r (rawCons witness z) xs instanceRun tailAt
  have edgeSourceAt := consAt applicationSeed edgeResult q (rawCons r (rawCons witness z))
    xs seedAt edgeResultAt
  have edgeAt : D B Γ (programGraph edge (edgeCodeTerm q witness r) xs) :=
    consAt (literal 3 1) edgeSource (numeral 1) (rawCons q (rawCons r (rawCons witness z)))
      xs (literalGraph 1 xs) edgeSourceAt
  have outerTail := consAt edge nilCode (edgeCodeTerm q witness r) z xs edgeAt nilAt
  have outerResult := consAt (atSlot rawLeast 2) (consOf edge nilCode) after
    (rawCons (edgeCodeTerm q witness r) z) xs afterAt outerTail
  exact consAt (literal 3 2) (consOf (atSlot rawLeast 2) (consOf edge nilCode)) (numeral 2)
    (rawCons after (rawCons (edgeCodeTerm q witness r) z)) xs (literalGraph 2 xs) outerResult

#print axioms exact_BetaTargetCertificateTape

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramTapeProofV2
