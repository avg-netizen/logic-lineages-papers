module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectRootTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageCoreProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeJoinedLeastProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackImageApplicationProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedRootLeafProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectFrontProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectLookupProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectMaskGateProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectWrapperProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralJoinedRawFunctionLiftProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLambdaPrefixScopeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLeastOnFixedPointProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePassWindowSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof

/-! Frozen target SHA-256 f66034cdbee77bd37e382ec30d2a0acf31c04b02313b0617e2e0e5804cd363ae. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectRootProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm trans)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalLiteralAuxRootLeaf (leafAtAuxiliary)
open NumberedWindowInternalLiteralJoinedRawFunctionLiftProof (exact_OpenSelectedJoinedRawWindows)
open NumberedWindowInternalLiteralLambdaFrameProof (lambdaFallback)
open NumberedWindowInternalLiteralLambdaPrefixScopeProof (fiveInputsRename)
open NumberedWindowInternalLiteralLeastOnFixedPointProof (casesLeastOn)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparsePassWindowSyntaxProof (windowRename)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody rawConsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFramesTargetsV1 (typedConstructorFrames)
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headFrontLeaf headOther)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (annType)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageCoreProofV1 (exact_SparseConsCongruence)
open Paper16AccessibilityMilestoneStructuralStackExchangeJoinedLeastProofV1 (exact_JoinedStructuralLeastLaws)
open Paper16AccessibilityMilestoneStructuralStackImageApplicationProofV2 (exact_JoinedWindowMinimum)
open Paper16AccessibilityMilestoneWrappedJoinedRootLeafProofV1
  (exact_OpenStrictDualSelectedRootLeaf exact_OpenHeadFrontUnderlying)
open Paper16AccessibilityMilestoneWrappedJoinedSelectFrontProofV1 (exact_OpenAuxSelectFrontLeaf)
open Paper16AccessibilityMilestoneWrappedJoinedSelectFrontTargetsV1 (selectFrontLeaf)
open Paper16AccessibilityMilestoneWrappedJoinedSelectLookupProofV1 (exact_OpenPhysicalSelectLookup)
open Paper16AccessibilityMilestoneWrappedJoinedSelectLookupTargetsV1 (SelectLookupReports)
open Paper16AccessibilityMilestoneWrappedJoinedSelectMaskGateProofV1 (exact_OpenCommonMaskedSelectGate)
open Paper16AccessibilityMilestoneWrappedJoinedSelectRootTargetsV2
open Paper16AccessibilityMilestoneWrappedJoinedSelectWrapperProofV1 (exact_SelectWrapperFromPhysicalRoute)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem keepComp {β γ : Type} {Δ : List (Formula β)} {Θ : List (Formula γ)}
    {j : α → β} {k : β → γ} (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ)
    (stay : ∀ f ∈ Δ, f.relabel k ∈ Θ) : ∀ f ∈ Γ, f.relabel (k ∘ j) ∈ Θ := by
  intro f hf
  simpa only [formulaRelabelComposition] using stay (f.relabel j) (keep f hf)

private theorem witnessRename {β : Type} (p : OTerm α) (j : α → β) :
    (rootWitnessTerm p).relabel j = rootWitnessTerm (p.relabel j) := by
  simp only [rootWitnessTerm,rawConsRename,zRelabel]

private theorem keepLookup {Δ : List (Formula α)}
    (keep : ∀ f ∈ Γ, f ∈ Δ)
    {ctx ty q w r p f ann label bs es flag index domains code chosen : OTerm α} {extra : Bool}
    (held : SelectLookupReports B Γ ctx ty q w r p f ann label bs es flag index domains code chosen extra) :
    SelectLookupReports B Δ ctx ty q w r p f ann label bs es flag index domains code chosen extra := by
  let lift {g : Formula α} (h : D B Γ g) : D B Δ g := h.map (Derivation.weakening keep)
  refine ⟨lift held.numbered,lift held.payloadFields,?_,lift held.parsed,lift held.lookup,lift held.member,lift held.seed⟩
  cases extra
  · exact lift held.flagValue
  · obtain ⟨v,h⟩ := held.flagValue
    exact ⟨v,lift h⟩

set_option maxHeartbeats 1250000 in
theorem exact_OpenCommonSelectReattachment : OpenCommonSelectReattachment := by
  intro S K F Decl DA R TV HV fallback oldLeaf s Pl Tg base V Va H Pex X baseM C Q Base L U cv i Qc
    selectedLeaf combined leaf old closed decl headers ranks A fuel Hraw wrapped scalarEq rawEq typed
    α Γ ctx ty q w r payload fields B arity inherited envelope frame shape checked
  rw [rawEq]
  let goal := programGraph wrapped (suc z) ![ctx,ty,q,w,r]
  let Ann := annType F Decl
  let other := lambdaFallback (headOther (typedConstructorFrames Ann))
  let full := rawCons (numeral 2) (packedBody fields)
  let baseLeaf := leafAtAuxiliary combined
  let E := NumberedWindowInternalLiteralTypedMemoUnfoldingProof.recursiveTypedMemo Base
  obtain ⟨packedQ,packedR⟩ :=
    exact_OpenSelectedJoinedRawWindows s base Tg V TV baseM leaf other ctx ty q w r inherited
  have sourceWindow : D B Γ (windowAt Q ctx ty q) := packedQ
  have targetWindow : D B Γ (windowAt Q ctx ty r) := packedR
  have sameTail := exact_SparseConsCongruence B α Γ payload full z z shape ⟨refl z⟩
  have sameRoot := exact_SparseConsCongruence B α Γ z z (rawCons payload z) (rawCons full z) ⟨refl z⟩ sameTail
  have canonical : D B Γ (eqn w (rootWitnessTerm full)) :=
    ⟨trans (Classical.choice envelope) (Classical.choice sameRoot)⟩
  have core := exact_OpenStrictDualSelectedRootLeaf C s leaf other base base Tg Va Tg B α Γ
    ctx ty q w r 2 fields (by decide) canonical inherited
  have atHead : leaf 2 = headFrontLeaf baseLeaf 2 := rfl
  rw [atHead] at core
  have underlying := exact_OpenHeadFrontUnderlying baseLeaf 2 B α Γ ![q,full,r] (by decide) core
  have atSelect : baseLeaf 2 = leafAtAuxiliary (selectFrontLeaf Ann K oldLeaf) 2 := rfl
  rw [atSelect] at underlying
  obtain ⟨lookup,mask⟩ := exact_OpenAuxSelectFrontLeaf Ann K oldLeaf B α Γ q full r underlying
  have align : ∀ n : Fin 3, D B Γ (eqn (![q,full,r] n) (![q,payload,r] n)) := by
    intro n
    exact Fin.cases ⟨refl q⟩ (Fin.cases (shape.map symm) (Fin.cases ⟨refl r⟩ (fun i => Fin.elim0 i))) n
  have rawLookup := inputsTransport _ (suc z) ![q,full,r] ![q,payload,r] align lookup
  have rawMask := inputsTransport _ (suc z) ![q,full,r] ![q,payload,r] align mask
  obtain ⟨_,_,_,reports⟩ := exact_JoinedStructuralLeastLaws s Pex base Tg V TV fallback
  have minimum := exact_JoinedWindowMinimum s base Tg V TV baseM E B α Γ ctx ty q sourceWindow
  apply casesLeastOn C E s ctx ty q goal minimum
  intro β j Δ src keep selected
  let c := ctx.relabel j
  let t := ty.relabel j
  let a := q.relabel j
  let cert := w.relabel j
  let b := r.relabel j
  let payload' := payload.relabel j
  let next := programGraph wrapped (suc z) ![c,t,a,cert,b]
  have before := reports B β Δ c t a src selected
  have env := renameInto envelope j Δ keep
  simp only [eqnRelabel,witnessRename] at env
  have trigger := renameInto checked j Δ keep
  simp only [programRename,tripleInputsRename,sucRelabel,zRelabel] at trigger
  have lookup' := renameInto rawLookup j Δ keep
  simp only [programRename,tripleInputsRename,sucRelabel,zRelabel] at lookup'
  simp only [goal,programRename,fiveInputsRename,sucRelabel,zRelabel]
  apply exact_OpenPhysicalSelectLookup B β Δ c t a cert b payload' next env trigger lookup'
  intro γ k Θ f ann label bs es flag index domains code chosen extra stay origin
  let ren := k ∘ j
  let retain := keepComp keep stay
  let c' := ctx.relabel ren
  let t' := ty.relabel ren
  let a' := q.relabel ren
  let cert' := w.relabel ren
  let b' := r.relabel ren
  let p' := payload.relabel ren
  let src' := src.relabel k
  have original := renameInto inherited ren Θ retain
  have envelope' := renameInto envelope ren Θ retain
  have frame' := renameInto frame ren Θ retain
  have checked' := renameInto checked ren Θ retain
  simp only [programRename,fiveInputsRename,tripleInputsRename,sucRelabel,zRelabel] at original frame' checked'
  simp only [eqnRelabel,witnessRename] at envelope'
  have physical : SelectLookupReports B Θ c' t' a' cert' b' p' f ann label bs es flag index domains code chosen extra := by
    simpa only [c',t',a',cert',b',p',ren,c,t,a,cert,b,payload',Term.relabel_relabel] using origin
  simp only [next,programRename,fiveInputsRename,sucRelabel,zRelabel,c,t,a,cert,b,Term.relabel_relabel]
  apply exact_SelectWrapperFromPhysicalRoute S K C cv TV i Q L Hraw Qc old B γ Θ c' t' a' cert' b' p'
    flag index domains original envelope' frame' physical.payloadFields checked'
  intro Ξ contains context _
  let lift {g : Formula γ} (h : D B Θ g) : D B Ξ g := h.map (Derivation.weakening contains)
  have prior : D B Ξ (programGraph L (suc src') ![c',t',a']) := by
    simpa only [programRename,tripleInputsRename,sucRelabel,c',t',a',src',ren,c,t,a,Term.relabel_relabel] using
      lift (renameInto before k Θ stay)
  have left : D B Ξ (windowAt Q c' t' a') := by
    simpa only [windowRename,c',t',a'] using lift (renameInto sourceWindow ren Θ retain)
  have right : D B Ξ (windowAt Q c' t' b') := by
    simpa only [windowRename,c',t',b'] using lift (renameInto targetWindow ren Θ retain)
  have mask' := renameInto rawMask ren Θ retain
  simp only [programRename,tripleInputsRename,sucRelabel,zRelabel] at mask'
  exact exact_OpenCommonMaskedSelectGate S K F Decl DA R TV HV fallback closed decl headers ranks
    A fuel scalarEq typed γ Ξ c' t' a' cert' b' p' f ann label bs es flag index domains code chosen src' extra
    (keepLookup contains physical) (lift envelope') context left prior right (lift mask')

#print axioms exact_OpenCommonSelectReattachment

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectRootProofV1
