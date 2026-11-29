module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLabelCallsTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepExtProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentLabelProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedLowerRootProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedMarkRootProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatChildCallsProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralCoveredMemoObservationsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenNodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof

/-! Frozen target SHA-256 b75f33e8b67c73b1d339fb28d7f27d3617c4899255ebed0c4ded02798f10ea12. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLabelCallsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalLiteralCoveredMemoObservationsProof (exact_OpenCoveredMemoObservations)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (exact_OpenJoinedAuxiliaryWindow)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelope (field)
open NumberedWindowInternalSparsePathEnvelopeOpenNodeProof (packedNode)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot)
open NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof (onTape)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelTargetsV2 (rawRootAt)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatRawTargetsV1 (compiledStat statRaw)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (markPayload lowerPayload)
open Paper16AccessibilityMilestoneConstructorStepExtProofV1 (otherRoot)
open Paper16AccessibilityMilestoneSharedExchangeTransparentLabelProofV1 (exact_OpenTransparentLabelTypedRaw)
open Paper16AccessibilityMilestoneSharedExchangeTransparentLabelTargetsV1 (LabelEndpointReports)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (annType)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andR)
open Paper16AccessibilityMilestoneWrappedJoinedLowerRootProofV1 (exact_OpenCommonLowerReattachment)
open Paper16AccessibilityMilestoneWrappedJoinedMarkRootProofV1 (exact_OpenCommonMarkReattachment)
open Paper16AccessibilityMilestoneWrappedJoinedStatChildCallsProofV1 (exact_OpenStatChildCalls)
open Paper16AccessibilityMilestoneWrappedJoinedStatLabelCallsTargetsV2
open Paper16AccessibilityMilestoneWrappedJoinedStatLabelStepTargetsV1 (StatStepEndpoints)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem nonStatRoot (tag : Nat) (different : tag ≠ 4)
    (ctx ty q payload r : OTerm α) (fields : List (OTerm α))
    (packed : D B Γ (eqn payload (rawCons (numeral tag) (packedBody fields)))) :
    D B Γ (programGraph (rawRootAt 4 1) z ![ctx,ty,q,rootWitnessTerm payload,r]) := by
  let w := rootWitnessTerm payload
  let xs : Fin 3 → OTerm α := ![q,w,r]
  have f := (packedNode (body := B) (Γ := Γ) (literal 1 0) (numeral 0) [payload] (literalGraph 0 ![w])).2.1
  have selected : D B Γ (programGraph (frameSlot 0 1) payload xs) :=
    onTape (field 0) 1 payload xs f
  exact otherRoot 4 1 tag different ctx ty q w r payload fields selected packed

set_option maxHeartbeats 1400000 in
theorem exact_OpenStatLabelCalls : OpenStatLabelCalls := by
  intro S K F Decl DA R TV HV fallback origin leaves Hraw s Pl Tg base V Va H Pex X baseM C Q Base L U cv i
    Qc leaf old middle path decl headers hMark hLower B α Γ ctx ty head stored stamp bs es a b mq mr mw lq lr lw
    validCtx validTy
  let test := compiledStat S K C i Q L path permutation Qc
  have endpoints (q r : OTerm α) (known : StatStepEndpoints Q L i B Γ ctx ty q r a b) :
      LabelEndpointReports B Γ Va
        (NumberedWindowInternalLiteralCoveredMemo.coveredMemoWindow C s base Tg Va)
        (NumberedWindowInternalLiteralStrictSealedWindowProof.strictSealedWindow C s base Tg) ctx ty q r := by
    obtain ⟨strictSrc,coveredSrc⟩ :=
      (exact_OpenJoinedAuxiliaryWindow s base Tg V TV baseM ctx ty q).mp known.sourceWindow
    obtain ⟨strictDst,coveredDst⟩ :=
      (exact_OpenJoinedAuxiliaryWindow s base Tg V TV baseM ctx ty r).mp known.targetWindow
    have src := andR (exact_OpenCoveredMemoObservations C s base Tg Va ctx ty q coveredSrc)
    have dst := andR (exact_OpenCoveredMemoObservations C s base Tg Va ctx ty r coveredDst)
    exact ⟨src,dst,coveredSrc,coveredDst,strictSrc,strictDst⟩
  have both := exact_OpenTransparentLabelTypedRaw C s (annType F Decl) Decl Va Tg Tg U base base origin leaves
    hMark hLower B α Γ ctx ty head stored stamp bs es
  constructor
  · intro storedHead known
    have baseStep := both.1 storedHead (endpoints mq mr known)
    have wrapped : D B Γ (programGraph (statRaw cv TV test middle) (suc z) ![ctx,ty,mq,mw,mr]) :=
      exact_OpenCommonMarkReattachment S K F Decl DA R TV HV fallback leaves Hraw decl headers
        B α Γ ctx ty mq mw mr stamp ⟨refl _⟩ baseStep
    have noStat := nonStatRoot (B := B) (Γ := Γ) 0 (by decide) ctx ty mq (markPayload stamp) mr [stamp] ⟨refl _⟩
    exact exact_OpenStatChildCalls i cv TV test middle L B α Γ ctx ty mq mw mr a b validCtx validTy
      known.targetScalar known.sourceLeast known.targetLeast noStat wrapped
  · intro known
    have baseStep := both.2 (endpoints lq lr known)
    have wrapped : D B Γ (programGraph (statRaw cv TV test middle) (suc z) ![ctx,ty,lq,lw,lr]) :=
      exact_OpenCommonLowerReattachment S K F Decl DA R TV HV fallback leaves Hraw decl headers
        B α Γ ctx ty lq lw lr ⟨refl _⟩ baseStep
    have noStat := nonStatRoot (B := B) (Γ := Γ) 1 (by decide) ctx ty lq lowerPayload lr [] ⟨refl _⟩
    exact exact_OpenStatChildCalls i cv TV test middle L B α Γ ctx ty lq lw lr a b validCtx validTy
      known.targetScalar known.sourceLeast known.targetLeast noStat wrapped

#print axioms exact_OpenStatLabelCalls

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLabelCallsProofV1
