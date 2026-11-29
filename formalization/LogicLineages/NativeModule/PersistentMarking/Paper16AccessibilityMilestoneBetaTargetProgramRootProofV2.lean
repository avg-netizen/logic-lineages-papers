module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramRootTargetsV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralRootPayloadProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicCoveredCasesProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicRawGuardOpenProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawRunRootChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAuxRootLeafOpenProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicAuxShapeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicFallbackDecoderProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseTypedRawChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairGraphProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.GuardedSourceSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionClosureLogicProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.SourceComputabilityCompletion.OriginalRawSyntaxTransportInternalConstructorSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramRootProofV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators
open ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalControlGraphSupportProof (outputTransport equalEqn)
open ID1Completion.InternalRecursionClosureLogicProof (closedApply)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionRecover)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn zRelabel)
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open ID1Completion.SourceComputabilityCompletion.OriginalRawSyntaxTransportInternalConstructorSupportProof
  (numeralNeApply)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit exact_OpenLiteralRootCaseElimination)
open NumberedWindowInternalLiteralRootDispatchNumericProof (root)
open NumberedWindowInternalLiteralRootPayloadProof (exact_OpenLiteralRootPayload)
open NumberedWindowInternalSparsePair (fieldCons)
open NumberedWindowInternalSparsePairGraphProof (consGraph)
open NumberedWindowInternalSparsePairChecks (exact_OpenFieldConsInjective)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody rawConsRename)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open NumberedWindowInternalSparseRawRunRootChecks (exact_OpenRootOwnRun)
open NumberedWindowInternalSparseTypedRawChecks (exact_OpenTypedRaw5)
open NumberedWindowInternalLiteralAuxFallback (sourceIsAux auxiliaryFallback)
open NumberedWindowInternalLiteralAuxRootLeaf (leafAtAuxiliary)
open NumberedWindowInternalLiteralAuxRootLeafOpenProof (betaFacts)
open NumberedWindowInternalLiteralAtomicTickNumericProof (atomicRoot atomicFallback)
open NumberedWindowInternalLiteralAtomicAuxShapeProof (exact_OpenAuxiliaryNotAtoms)
open NumberedWindowInternalLiteralAtomicFallbackDecoderProof (exact_OpenAtomicRootNonAtom)
open NumberedWindowInternalLiteralAtomicRawGuardProof (guardedRaw)
open NumberedWindowInternalLiteralAtomicRawGuardOpenProof (exact_OpenLiteralAtomicRawUnderlying)
open NumberedWindowInternalLiteralDualTypedRawProof (exact_OpenDualTypedRawEndpoints)
open NumberedWindowInternalLiteralStrictDualChildProof (strictDualRaw)
open NumberedWindowInternalLiteralStrictSealedWindowProof (strictSealedWindow)
open NumberedWindowInternalLiteralCoveredMemo (coveredMemoWindow)
open NumberedWindowInternalLiteralBoundedFallback (fallback)
open NumberedWindowInternalLiteralBetaLeafProof (withBetaLeaf)
open NumberedWindowInternalLiteralHopCarrier (rawWithTarget targetGate)
open Paper16AccessibilityMilestoneBetaTargetProgramRootTargetsV2

attribute [local irreducible] programGraph

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem incompatiblePayload (tag : Nat) (neq : tag ≠ 6)
    (fields : List (OTerm α))
    (shape : D B Γ (eqn betaPayload (rawCons (numeral tag) (packedBody fields)))) :
    D B Γ (⊥ : Formula α) := by
  let payload : OTerm α := betaPayload
  let body := packedBody fields
  obtain ⟨shape⟩ := shape
  have read : D B Γ (programGraph fieldCons payload ![numeral tag,body]) :=
    outputTransport fieldCons (rawCons (numeral tag) body) payload ![numeral tag,body]
      ⟨symm shape⟩ (consGraph (numeral tag) body)
  obtain ⟨literal⟩ := (consGraph (body := B) (Γ := Γ) (numeral 6) (z : OTerm α))
  obtain ⟨read⟩ := read
  obtain ⟨injective⟩ := exact_OpenFieldConsInjective B α payload (numeral tag) body (numeral 6) z
  obtain ⟨both⟩ := closedApply ⟨injective⟩ ⟨Derivation.conjunctionIntroduction read literal⟩
  have same := Derivation.conjunctionLeft both
  rw [equalEqn] at same
  exact ⟨numeralNeApply tag 6 neq same⟩

private theorem literalRoute (leaf : Nat → Program 3) (q r : OTerm α)
    (aux : D B Γ (bit sourceIsAux ![q,betaPayload,r]))
    (accepted : D B Γ (bit (root (leafAtAuxiliary leaf)) ![q,betaPayload,r])) :
    D B Γ (bit (leaf 6) ![q,betaPayload,r]) := by
  apply exact_OpenLiteralRootCaseElimination (leafAtAuxiliary leaf) ![q,betaPayload,r]
    (bit (leaf 6) ![q,betaPayload,r]) accepted
  intro tag arity _ Δ keep chosen state
  by_cases h : tag = 6
  · subst tag
    obtain ⟨checks⟩ := betaFacts leaf ![q,betaPayload,r]
      (aux.map (Derivation.weakening keep)) state
    exact ⟨Derivation.conjunctionLeft checks⟩
  · apply exact_OpenLiteralRootPayload tag arity q betaPayload r
      (bit (leaf 6) ![q,betaPayload,r]) chosen
    intro β j Θ fields _ _ eq _
    have bad := incompatiblePayload tag h fields
      (by simpa only [betaPayload,rawConsRename,numeralRename,zRelabel] using eq)
    exact bad.map Derivation.explosion

theorem exact_LiteralBetaRootLeaf : LiteralBetaRootLeaf := by
  intro C s U rawBase base leaf other rawT V T i cv tv L B α Γ ctx ty q r w betaLeaf raw aux accepted
  let p := root (leafAtAuxiliary betaLeaf)
  let g := fallback other
  let W := coveredMemoWindow C s rawBase rawT V
  let Z := strictSealedWindow C s base T
  let dual := strictDualRaw C s betaLeaf other rawBase base rawT V T
  let args : Fin 5 → OTerm α := ![ctx,ty,q,w,r]
  obtain ⟨held⟩ := conjunctionRecover (guardedRaw dual) (targetGate i cv tv L) args accepted
  have unwrapped := exact_OpenLiteralAtomicRawUnderlying dual args ⟨Derivation.conjunctionLeft held⟩
  obtain ⟨checked⟩ := exact_OpenDualTypedRawEndpoints p g W Z V ctx ty q w r unwrapped
  let Q := atomicRoot p
  let F := auxiliaryFallback (atomicFallback g)
  obtain ⟨typed⟩ := exact_OpenTypedRaw5 B Q F W V α Γ ctx ty q w r
  have guards := Derivation.implicationElimination (Derivation.conjunctionLeft typed)
    (Derivation.conjunctionLeft checked)
  obtain ⟨recoverRoot⟩ := exact_OpenRootOwnRun B Q F α q betaPayload r
  have rootRun : D B Γ (bit Q ![q,betaPayload,r]) :=
    closedApply ⟨Derivation.conjunctionRight recoverRoot⟩
      ⟨Derivation.conjunctionRight (Derivation.conjunctionLeft guards)⟩
  obtain ⟨notAtoms⟩ := exact_OpenAuxiliaryNotAtoms q betaPayload r aux
  exact literalRoute betaLeaf q r aux
    (exact_OpenAtomicRootNonAtom p q betaPayload r (suc z)
      ⟨Derivation.conjunctionLeft notAtoms⟩ ⟨Derivation.conjunctionRight notAtoms⟩ rootRun)

#print axioms exact_LiteralBetaRootLeaf

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramRootProofV2
