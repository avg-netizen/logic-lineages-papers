module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatTerminalReplayTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatActualCountdownProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatAtomReadProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatCountdownSyntaxProofV3
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLabelStepProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralOpenMatchedReportProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicApplicationShapeObjectControlProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseAddressTransitivityBinderProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScalarEdgeDefinitions

/-! Frozen target SHA-256 2a29bfdb7906cf2ec13b705737c5a7cee177e24d913f74e89023ffd511e839dc. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatTerminalReplayProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalAtomicApplicationShapeObjectControlProof (acceptsGraph)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralFiniteScalarGuardProof (finiteCodes)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralTypeMembershipTargets (literalMembership)
open NumberedWindowInternalLiteralOpenMatchedReportProof (membershipRename)
open NumberedWindowInternalMatchReductionTargets (suppliedEdge)
open NumberedWindowInternalSparseAddressSingletonTargets (singletonCertificate)
open NumberedWindowInternalSparseAddressTransitivityBinderProof (provide suppliedEdgeRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparsePassWindowSyntaxProof (windowRename)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparseScalarEdge (windowTape)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (markInput labelOutput markPayload)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1 (exchangeImageUnaryRename)
open Paper16AccessibilityMilestoneWrappedJoinedStatActualCountdownProofV2 (exact_OpenActualStatLowerCountdown)
open Paper16AccessibilityMilestoneWrappedJoinedStatAtomReadProofV1 (exact_OpenStatTerminalAtoms)
open Paper16AccessibilityMilestoneWrappedJoinedStatCountdownSyntaxProofV3 (addressRename)
open Paper16AccessibilityMilestoneWrappedJoinedStatLabelStepProofV1 (exact_OpenStatLabelSingletons)
open Paper16AccessibilityMilestoneWrappedJoinedStatLabelStepTargetsV1 (StatStepEndpoints)
open Paper16AccessibilityMilestoneWrappedJoinedStatTerminalReplayTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem moveRaw {β : Type} (P : Program 3) (out ctx ty q : OTerm α) (raw : OTerm β)
    (j : α → β) (Δ : List (Formula β)) (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ)
    (e : D B Δ (eqn (q.relabel j) raw)) (h : D B Γ (programGraph P (suc out) ![ctx,ty,q])) :
    D B Δ (programGraph P (suc (out.relabel j)) ![ctx.relabel j,ty.relabel j,raw]) := by
  have moved := renameInto h j Δ keep
  rw [programRename,tripleInputsRename,sucRelabel] at moved
  apply inputsTransport P (suc (out.relabel j)) ![ctx.relabel j,ty.relabel j,q.relabel j]
    ![ctx.relabel j,ty.relabel j,raw] _ moved
  exact fun i => Fin.cases ⟨refl _⟩ (Fin.cases ⟨refl _⟩ (Fin.cases e (fun k => Fin.elim0 k))) i

private theorem moveUnary {β : Type} (P : Program 1) (x : OTerm α) (j : α → β)
    (Δ : List (Formula β)) (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ) (h : D B Γ (unary P (suc z) x)) :
    D B Δ (unary P (suc z) (x.relabel j)) := by
  simpa only [exchangeImageUnaryRename,sucRelabel,zRelabel] using renameInto h j Δ keep

private theorem stepAt {β : Type} (Q L : Program 3) (i : Program 1) (ctx ty q r a b : OTerm α)
    (u v : OTerm β) (j : α → β) (Δ : List (Formula β)) (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ)
    (left : D B Δ (eqn (q.relabel j) u)) (right : D B Δ (eqn (r.relabel j) v))
    (h : StatStepEndpoints Q L i B Γ ctx ty q r a b) :
    StatStepEndpoints Q L i B Δ (ctx.relabel j) (ty.relabel j) u v (a.relabel j) (b.relabel j) :=
  { sourceWindow := by simpa only [zRelabel,windowAt,windowTape] using moveRaw Q z ctx ty q u j Δ keep left h.sourceWindow
    targetWindow := by simpa only [zRelabel,windowAt,windowTape] using moveRaw Q z ctx ty r v j Δ keep right h.targetWindow
    sourceLeast := moveRaw L a ctx ty q u j Δ keep left h.sourceLeast
    targetLeast := moveRaw L b ctx ty r v j Δ keep right h.targetLeast
    targetScalar := by simpa only [addressRename] using moveUnary i (addressTerm ctx ty b) j Δ keep h.targetScalar }

set_option maxHeartbeats 840000 in
theorem exact_OpenActualStatTerminalReplay : OpenActualStatTerminalReplay := by
  intro S K F Decl DA R TV HV fallback origin leaves Hraw s Pl Tg base V Va H Pex X baseM C Q Base L U cv i Qc
    leaf old middle path decl headers hMark hLower B α Γ ctx ty q r a b parsed valid finite typed terminal
  let goal := suppliedEdge path (addressTerm ctx ty a) (addressTerm ctx ty b)
  apply exact_OpenStatTerminalAtoms Decl B α Γ q r goal terminal
  · intro β j Δ head stored stamp bs keep left right declaration
    let c := ctx.relabel j
    let t := ty.relabel j
    let u := a.relabel j
    let v := b.relabel j
    let sourceRaw := markInput head bs
    let targetRaw := labelOutput head stored stamp bs z
    let cert := singletonCertificate v sourceRaw (rootWitnessTerm (markPayload stamp)) targetRaw
    have endpoints := stepAt Q L i ctx ty q r a b sourceRaw targetRaw j Δ keep left right typed
    have step := exact_OpenStatLabelSingletons S K F Decl DA R TV HV fallback origin leaves Hraw
      decl headers hMark hLower B β Δ c t head stored stamp bs z u v
      (moveUnary cv ctx j Δ keep parsed) (moveUnary TV ty j Δ keep valid)
    have pathRun : D B Δ (programGraph path (suc z) ![addressTerm c t u,cert,addressTerm c t v]) :=
      step.1 declaration endpoints
    rw [← acceptsGraph] at pathRun
    have done := provide path (addressTerm c t u) cert (addressTerm c t v) pathRun
    simpa only [goal,suppliedEdgeRename,addressRename,c,t,u,v] using done
  · intro β j Δ head stored low high bs es keep left right strict
    let c := ctx.relabel j
    let t := ty.relabel j
    let u := a.relabel j
    let v := b.relabel j
    let sourceRaw := labelOutput head stored high bs es
    let targetRaw := labelOutput head stored low bs es
    have endpoints := stepAt Q L i ctx ty q r a b sourceRaw targetRaw j Δ keep left right typed
    have finite' := renameInto finite j Δ keep
    rw [membershipRename] at finite'
    have done := exact_OpenActualStatLowerCountdown S K F Decl DA R TV HV fallback origin leaves Hraw
      decl headers hMark hLower B β Δ c t head stored low high bs es u v
      (moveUnary cv ctx j Δ keep parsed) (moveUnary TV ty j Δ keep valid) finite'
      endpoints.sourceWindow strict endpoints.sourceLeast endpoints.targetLeast
    simpa only [goal,suppliedEdgeRename,addressRename,c,t,u,v] using done

#print axioms exact_OpenActualStatTerminalReplay

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatTerminalReplayProofV1
