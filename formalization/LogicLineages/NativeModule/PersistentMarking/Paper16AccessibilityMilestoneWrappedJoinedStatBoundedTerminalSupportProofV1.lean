module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBoundedTerminalTargetsV3
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatWitnessWrapProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatCountdownSyntaxProofV3
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralOpenMatchedReportProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseAddressTransitivityBinderProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListCodecDecompositionSupportProof

/-! Frozen target SHA-256 8729c596ec66482fd3d64a4caa2bc45d439f663e5bab4bc72b56bbd9bbc7fd3b. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBoundedTerminalSupportProofV1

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
open Paper16AccessibilityMilestoneWrappedJoinedStatCountdownSyntaxProofV3 (addressRename)
open Paper16AccessibilityMilestoneWrappedJoinedStatLabelStepTargetsV1 (StatStepEndpoints)
open Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapProofV1 (exact_StatLambdaWrapRows statLambdaWrapRename)
open Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapTargetsV1 (statLambdaWrap statLambdaWrapGraph)
open Paper16AccessibilityMilestoneWrappedJoinedStatMarkRunTargetsV1 (statTerminalPair)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (hopCodeTerm edgeCodeTerm)
open Paper16AccessibilityMilestoneWrappedJoinedStatWitnessWrapProofV1 (exact_StatWitnessWrapRows)
open Paper16AccessibilityMilestoneWrappedJoinedStatWitnessWrapTargetsV1 (statWitnessWrap statWitnessWrapGraph)
open Paper16AccessibilityMilestoneWrappedJoinedStatBoundedPeelReplayTargetsV3 (StatWitnessBudget)
open Paper16AccessibilityMilestoneWrappedJoinedStatBoundedTerminalTargetsV3

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

theorem orRename {β : Type} (p q : Formula α) (j : α → β) :
    (p ⊔ q).relabel j = p.relabel j ⊔ q.relabel j := rfl

theorem keepTwo {β γ : Type} {Δ : List (Formula β)} {Ω : List (Formula γ)}
    {j : α → β} {k : β → γ} (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ)
    (stay : ∀ f ∈ Δ, f.relabel k ∈ Ω) :
    ∀ f ∈ Γ, f.relabel (k ∘ j) ∈ Ω := by
  intro f h
  simpa only [formulaRelabelComposition] using stay _ (keep f h)

theorem binderCases (bs : OTerm α) (goal : Formula α)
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

theorem wrapLeaf (list q raw changed : OTerm α)
    (same : D B Γ (eqn raw changed)) (held : D B Γ (statLambdaWrapGraph q list raw)) :
    D B Γ (statLambdaWrapGraph q list changed) :=
  inputsTransport statLambdaWrap q (Fin.cons list (Fin.cons raw Fin.elim0))
    (Fin.cons list (Fin.cons changed Fin.elim0))
    (fun i => Fin.cases ⟨refl list⟩ (Fin.cases same (fun j => Fin.elim0 j)) i) held

theorem nilShape (p q a : OTerm α) (zero : D B Γ (eqn p z))
    (held : D B Γ (statLambdaWrapGraph q p a)) : D B Γ (eqn q a) := by
  have atZero : D B Γ (statLambdaWrapGraph q z a) :=
    inputsTransport statLambdaWrap q (Fin.cons p (Fin.cons a Fin.elim0))
      (Fin.cons z (Fin.cons a Fin.elim0))
      (fun i => Fin.cases zero (Fin.cases ⟨refl a⟩ (fun k => Fin.elim0 k)) i) held
  exact valueUnique statLambdaWrap q a (Fin.cons z (Fin.cons a Fin.elim0)) atZero
    ((exact_StatLambdaWrapRows B α Γ).1 a)

theorem moveGraph (P : Program 3) (out c t raw new : OTerm α)
    (same : D B Γ (eqn raw new)) (held : D B Γ (programGraph P out ![c,t,raw])) :
    D B Γ (programGraph P out ![c,t,new]) :=
  inputsTransport P out ![c,t,raw] ![c,t,new]
    (fun i => Fin.cases ⟨refl c⟩ (Fin.cases ⟨refl t⟩ (Fin.cases same (fun k => Fin.elim0 k))) i) held

theorem moveEnds {β : Type} (Q L : Program 3) (i : Program 1)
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

theorem hopRename {β : Type} (d q w r : OTerm α) (j : α → β) :
    (hopCodeTerm d q w r).relabel j =
      hopCodeTerm (d.relabel j) (q.relabel j) (w.relabel j) (r.relabel j) := by
  simp only [hopCodeTerm,edgeCodeTerm,rawConsRename,sucRelabel,zRelabel]

theorem nilWitness (binders root : OTerm α) (zero : D B Γ (eqn binders z)) :
    D B Γ (statWitnessWrapGraph root binders root) :=
  inputsTransport statWitnessWrap root (Fin.cons z (Fin.cons root Fin.elim0))
    (Fin.cons binders (Fin.cons root Fin.elim0))
    (fun i => Fin.cases (zero.map symm) (Fin.cases ⟨refl root⟩ (fun j => Fin.elim0 j)) i)
    ((exact_StatWitnessWrapRows B α Γ).1 root)

theorem moveBudget {β : Type} (binders cap W : OTerm α) (j : α → β) (Δ : List (Formula β))
    (keep : ∀ p ∈ Γ, p.relabel j ∈ Δ) (fit : StatWitnessBudget B Γ binders cap W) :
    StatWitnessBudget B Δ (binders.relabel j) (cap.relabel j) (W.relabel j) := by
  constructor
  · intro γ k Ω w stay observed
    have got := fit.lower γ (k ∘ j) Ω w (keepTwo keep stay)
      (by simpa only [Term.relabel_relabel] using observed)
    simpa only [Term.relabel_relabel] using got
  · intro γ k Ω stamp w stay active observed
    have got := fit.mark γ (k ∘ j) Ω stamp w (keepTwo keep stay)
      (by simpa only [Term.relabel_relabel] using active)
      (by simpa only [Term.relabel_relabel] using observed)
    simpa only [Term.relabel_relabel] using got

#print axioms binderCases
#print axioms moveBudget
#print axioms nilWitness

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBoundedTerminalSupportProofV1
