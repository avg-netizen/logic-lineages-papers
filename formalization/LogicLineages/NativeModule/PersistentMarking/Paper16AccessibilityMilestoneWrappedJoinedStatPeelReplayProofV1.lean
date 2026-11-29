module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatPeelReplayTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatAtomReadProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatCountdownSyntaxProofV3
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatMarkRunProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatTerminalReplayProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatWrappedCountdownProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatWrappedMarkProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralOpenMatchedReportProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseAddressTransitivityBinderProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListCodecDecompositionSupportProof

/-! Frozen target SHA-256 51dcffa41009a304c7103a29dca6c5e67ac8d6149bc889ee92547400760a514d. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatPeelReplayProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalControlGraphSupportProof (programRename valueUnique zeroSuccessorCases)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalListCodec (headCode tailCode)
open ID1Completion.InternalListCodecDecompositionSupportProof (reconstructNonzero nonzeroRename)
open ID1Completion.InternalListCodecSupportProof (consGraph consGraphRename)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm trans sucNeZeroApply)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralOpenMatchedReportProof (membershipRename)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalFreshProbeDispatchOriginalWindowTargets (sourceWindow)
open NumberedWindowInternalLiteralFiniteScalarGuardProof (finiteCodes)
open NumberedWindowInternalLiteralTypeMembershipTargets (literalMembership)
open NumberedWindowInternalMatchReductionTargets (suppliedEdge)
open NumberedWindowInternalSparseAddressTransitivityBinderProof (suppliedEdgeRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename tripleInputsRename)
open NumberedWindowInternalSparsePassWindowSyntaxProof (windowRename)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (inputsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseScalarEdge (windowTape)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (markInput labelOutput)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1 (exchangeImageUnaryRename)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (hyp impI wk)
open Paper16AccessibilityMilestoneWrappedJoinedStatAtomReadProofV1 (exact_OpenStatTerminalAtoms)
open Paper16AccessibilityMilestoneWrappedJoinedStatCountdownSyntaxProofV3 (addressRename)
open Paper16AccessibilityMilestoneWrappedJoinedStatLabelStepTargetsV1 (StatStepEndpoints)
open Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapProofV1 (exact_StatLambdaWrapRows statLambdaWrapRename)
open Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapTargetsV1 (statLambdaWrap statLambdaWrapGraph)
open Paper16AccessibilityMilestoneWrappedJoinedStatMarkRunTargetsV1 (statTerminalPair)
open Paper16AccessibilityMilestoneWrappedJoinedStatTerminalReplayProofV1 (exact_OpenActualStatTerminalReplay)
open Paper16AccessibilityMilestoneWrappedJoinedStatWrappedCountdownProofV1 (exact_OpenActualStatWrappedLowerCountdown)
open Paper16AccessibilityMilestoneWrappedJoinedStatWrappedMarkProofV1 (exact_OpenActualStatWrappedMark)
open Paper16AccessibilityMilestoneWrappedJoinedStatPeelReplayTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem orRename {β : Type} (p q : Formula α) (j : α → β) :
    (p ⊔ q).relabel j = p.relabel j ⊔ q.relabel j := rfl

private theorem keepTwo {β γ : Type} {Δ : List (Formula β)} {Ω : List (Formula γ)}
    {j : α → β} {k : β → γ} (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ)
    (stay : ∀ f ∈ Δ, f.relabel k ∈ Ω) :
    ∀ f ∈ Γ, f.relabel (k ∘ j) ∈ Ω := by
  intro f h
  simpa only [formulaRelabelComposition] using stay _ (keep f h)

private theorem binderCases (bs : OTerm α) (goal : Formula α)
    (zero : D B (eqn bs z :: Γ) goal)
    (next : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (d tail : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (consGraph (bs.relabel j) d tail) → D B Δ (goal.relabel j)) : D B Γ goal := by
  apply zeroSuccessorCases Γ bs goal zero
  intro β j Δ p keep eq
  let list := bs.relabel j
  have hn : D B Δ (eqn list z).not := by
    apply impI
    obtain ⟨same⟩ := wk (g := eqn list z) eq
    obtain ⟨zCase⟩ := (show D B (eqn list z :: Δ) (eqn list z) from hyp)
    exact ⟨sucNeZeroApply (ID1Completion.InternalTagArithmeticSupportProof.trans (symm same) zCase)⟩
  apply programCases headCode ![list] (goal.relabel j)
  intro γ k Ω d stay hdr
  rw [inputsRename] at hdr
  have positive := renameInto hn k Ω stay
  rw [nonzeroRename] at positive
  apply programCases tailCode ![list.relabel k] ((goal.relabel j).relabel k)
  intro δ m Ξ tail retain tl
  rw [inputsRename] at tl
  have hn' := renameInto positive m Ξ retain
  rw [nonzeroRename] at hn'
  have hd' := renameInto hdr m Ξ retain
  rw [programRename,inputsRename] at hd'
  have cell := reconstructNonzero ((list.relabel k).relabel m) (d.relabel m) tail hn' hd' tl
  let ren := m ∘ (k ∘ j)
  have done := next δ ren Ξ (d.relabel m) tail (keepTwo (keepTwo keep stay) retain)
    (by simpa only [list,ren,Term.relabel_relabel] using cell)
  simpa only [ren,formulaRelabelComposition] using done

private theorem wrapLeaf (list q raw changed : OTerm α)
    (same : D B Γ (eqn raw changed)) (held : D B Γ (statLambdaWrapGraph q list raw)) :
    D B Γ (statLambdaWrapGraph q list changed) :=
  inputsTransport statLambdaWrap q (Fin.cons list (Fin.cons raw Fin.elim0))
    (Fin.cons list (Fin.cons changed Fin.elim0))
    (fun i => Fin.cases ⟨refl list⟩ (Fin.cases same (fun j => Fin.elim0 j)) i) held

private theorem nilShape (p q a : OTerm α) (zero : D B Γ (eqn p z))
    (held : D B Γ (statLambdaWrapGraph q p a)) : D B Γ (eqn q a) := by
  have atZero : D B Γ (statLambdaWrapGraph q z a) :=
    inputsTransport statLambdaWrap q (Fin.cons p (Fin.cons a Fin.elim0))
      (Fin.cons z (Fin.cons a Fin.elim0))
      (fun i => Fin.cases zero (Fin.cases ⟨refl a⟩ (fun k => Fin.elim0 k)) i) held
  exact valueUnique statLambdaWrap q a (Fin.cons z (Fin.cons a Fin.elim0)) atZero
    ((exact_StatLambdaWrapRows B α Γ).1 a)

private theorem moveGraph (P : Program 3) (out c t raw new : OTerm α)
    (same : D B Γ (eqn raw new)) (held : D B Γ (programGraph P out ![c,t,raw])) :
    D B Γ (programGraph P out ![c,t,new]) :=
  inputsTransport P out ![c,t,raw] ![c,t,new]
    (fun i => Fin.cases ⟨refl c⟩ (Fin.cases ⟨refl t⟩ (Fin.cases same (fun k => Fin.elim0 k))) i) held

private theorem moveEnds {β : Type} (Q L : Program 3) (i : Program 1)
    (c t q r a b : OTerm α) (j : α → β) (Δ : List (Formula β))
    (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ)
    (known : StatStepEndpoints Q L i B Γ c t q r a b) :
    StatStepEndpoints Q L i B Δ (c.relabel j) (t.relabel j) (q.relabel j) (r.relabel j) (a.relabel j) (b.relabel j) :=
  { sourceWindow := by simpa only [windowRename] using renameInto known.sourceWindow j Δ keep
    targetWindow := by simpa only [windowRename] using renameInto known.targetWindow j Δ keep
    sourceLeast := by simpa only [programRename,tripleInputsRename,sucRelabel] using renameInto known.sourceLeast j Δ keep
    targetLeast := by simpa only [programRename,tripleInputsRename,sucRelabel] using renameInto known.targetLeast j Δ keep
    targetScalar := by simpa only [exchangeImageUnaryRename,sucRelabel,zRelabel,addressRename]
        using renameInto known.targetScalar j Δ keep }

set_option maxHeartbeats 1300000 in
theorem exact_OpenActualStatPeelReplay : OpenActualStatPeelReplay := by
  intro S K F Decl DA R TV HV fallback origin leaves Hraw s Pl Tg base V Va H Pex X baseM C Q Base L U cv i Qc
    leaf old middle path decl headers hMark hLower B α Γ binders ctx ty q r leafA leafB a b
    parsed typed finite original left right terminal
  let goal := suppliedEdge path (addressTerm ctx ty a) (addressTerm ctx ty b)
  have guards (β : Type) (j : α → β) (Δ : List (Formula β)) (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ) :
      D B Δ (unary cv (suc z) (ctx.relabel j)) ∧ D B Δ (unary TV (suc z) (ty.relabel j)) ∧
      D B Δ (literalMembership (finiteCodes (sourceWindow K)) (ty.relabel j)) := by
    have cx := renameInto parsed j Δ keep
    have tx := renameInto typed j Δ keep
    have ft := renameInto finite j Δ keep
    simp only [exchangeImageUnaryRename,sucRelabel,zRelabel] at cx tx
    rw [membershipRename] at ft
    exact ⟨cx,tx,ft⟩
  have marked (β : Type) (j : α → β) (Δ : List (Formula β)) (binder tail head stored stamp bs : OTerm β)
      (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ)
      (cons : D B Δ (consGraph (binders.relabel j) binder tail))
      (first : D B Δ (eqn (leafA.relabel j) (markInput head bs)))
      (last : D B Δ (eqn (leafB.relabel j) (labelOutput head stored stamp bs z)))
      (declaration : D B Δ (unary Decl stored head)) : D B Δ (goal.relabel j) := by
    have lx := renameInto left j Δ keep
    have ry := renameInto right j Δ keep
    rw [statLambdaWrapRename] at lx ry
    obtain ⟨cx,tx,_⟩ := guards β j Δ keep
    have sel := moveEnds Q L i ctx ty q r a b j Δ keep original
    have step := exact_OpenActualStatWrappedMark S K F Decl DA R TV HV fallback origin leaves Hraw
      decl headers hMark hLower B β Δ (binders.relabel j) binder tail (ctx.relabel j) (ty.relabel j)
      head stored stamp bs (q.relabel j) (r.relabel j) (a.relabel j) (b.relabel j) cx tx cons
      (wrapLeaf (binders.relabel j) (q.relabel j) _ _ first lx)
      (wrapLeaf (binders.relabel j) (r.relabel j) _ _ last ry) declaration sel
    simpa only [goal,suppliedEdgeRename,addressRename] using step
  have lowered (β : Type) (j : α → β) (Δ : List (Formula β)) (binder tail head stored low high bs es : OTerm β)
      (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ)
      (cons : D B Δ (consGraph (binders.relabel j) binder tail))
      (first : D B Δ (eqn (leafA.relabel j) (labelOutput head stored high bs es)))
      (last : D B Δ (eqn (leafB.relabel j) (labelOutput head stored low bs es)))
      (decrease : D B Δ (ID1Completion.InternalOriginalOrderSyntaxProof.ltF low high)) :
      D B Δ (goal.relabel j) := by
    have lx := renameInto left j Δ keep
    have ry := renameInto right j Δ keep
    rw [statLambdaWrapRename] at lx ry
    obtain ⟨cx,tx,ft⟩ := guards β j Δ keep
    have sel := moveEnds Q L i ctx ty q r a b j Δ keep original
    have step := exact_OpenActualStatWrappedLowerCountdown S K F Decl DA R TV HV fallback origin leaves Hraw
      decl headers hMark hLower B β Δ (binders.relabel j) binder tail (ctx.relabel j) (ty.relabel j)
      head stored low high bs es (q.relabel j) (r.relabel j) (a.relabel j) (b.relabel j) cx tx ft cons
      (wrapLeaf (binders.relabel j) (q.relabel j) _ _ first lx)
      (wrapLeaf (binders.relabel j) (r.relabel j) _ _ last ry) sel.sourceWindow decrease sel.sourceLeast sel.targetLeast
    simpa only [goal,suppliedEdgeRename,addressRename] using step
  apply binderCases binders goal
  · let G := eqn binders z :: Γ
    have leftEq := nilShape binders q leafA (show D B G (eqn binders z) from hyp) (wk left)
    have rightEq := nilShape binders r leafB (show D B G (eqn binders z) from hyp) (wk right)
    have shifted : StatStepEndpoints Q L i B G ctx ty leafA leafB a b :=
      { sourceWindow := by
          unfold windowAt windowTape
          exact moveGraph Q (suc z) ctx ty q leafA leftEq (wk original.sourceWindow)
        targetWindow := by
          unfold windowAt windowTape
          exact moveGraph Q (suc z) ctx ty r leafB rightEq (wk original.targetWindow)
        sourceLeast := moveGraph L (suc a) ctx ty q leafA leftEq (wk original.sourceLeast)
        targetLeast := moveGraph L (suc b) ctx ty r leafB rightEq (wk original.targetLeast)
        targetScalar := wk original.targetScalar }
    exact exact_OpenActualStatTerminalReplay S K F Decl DA R TV HV fallback origin leaves Hraw
      decl headers hMark hLower B α G ctx ty leafA leafB a b (wk parsed) (wk typed) (wk finite) shifted (wk terminal)
  · intro β j Δ binder tail keep cell
    have atom := renameInto terminal j Δ keep
    simp only [statTerminalPair,orRename,
      Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2.Accepted,programRename,binaryInputsRename,
      sucRelabel,zRelabel] at atom
    apply exact_OpenStatTerminalAtoms Decl B β Δ (leafA.relabel j) (leafB.relabel j) (goal.relabel j) atom
    · intro γ k Ω head stored stamp bs stay first last declaration
      let ren := k ∘ j
      have actual := renameInto cell k Ω stay
      rw [consGraphRename] at actual
      have step := marked γ ren Ω (binder.relabel k) (tail.relabel k) head stored stamp bs (keepTwo keep stay)
        (by simpa only [ren,Term.relabel_relabel] using actual)
        (by simpa only [ren,Term.relabel_relabel] using first)
        (by simpa only [ren,Term.relabel_relabel] using last) declaration
      simpa only [ren,formulaRelabelComposition] using step
    · intro γ k Ω head stored low high bs es stay first last decrease
      let ren := k ∘ j
      have actual := renameInto cell k Ω stay
      rw [consGraphRename] at actual
      have step := lowered γ ren Ω (binder.relabel k) (tail.relabel k) head stored low high bs es (keepTwo keep stay)
        (by simpa only [ren,Term.relabel_relabel] using actual)
        (by simpa only [ren,Term.relabel_relabel] using first)
        (by simpa only [ren,Term.relabel_relabel] using last) decrease
      simpa only [ren,formulaRelabelComposition] using step

#print axioms exact_OpenActualStatPeelReplay

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatPeelReplayProofV1
