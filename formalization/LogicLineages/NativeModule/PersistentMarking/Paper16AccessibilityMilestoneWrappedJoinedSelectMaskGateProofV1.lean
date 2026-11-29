module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectMaskGateTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedNumberedSourceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierShapeLeafProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCoherentErasureProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectChosenProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectGateProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectPrefixMaskProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectTypeProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLambdaPrefixScopeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePassWindowSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof

/-! Frozen target SHA-256 c78d1f0a06b3cf2a377f053ca7e96b1a521d0e676d9bb38053bceb88963215d9. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectMaskGateProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl trans)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowInternalLiteralLambdaPrefixScopeProof (fiveInputsRename)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename tripleInputsRename)
open NumberedWindowInternalSparsePassWindowSyntaxProof (windowRename)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBodyRename rawConsRename unaryRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof (graphRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedNumberedSourceProofV1 (exact_OpenLexicalTypedNumberedSource)
open Paper16AccessibilityMilestoneBetaTargetProgramLexicalCoherentFreshTargetsV3 (lexicalFormer)
open Paper16AccessibilityMilestoneCarrierShapeLeafProofV2 (exact_UnitAuxSyntaxHeaders)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput)
open Paper16AccessibilityMilestoneConstructorRuleRowsSelectTapeTargetsV3 (compiledSelect)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (annType)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackCoherentErasureProofV1 (exact_CoherentWindowErasure)
open Paper16AccessibilityMilestoneWrappedJoinedSelectChosenProofV1 (exact_OpenSelectChosenWindowLeast)
open Paper16AccessibilityMilestoneWrappedJoinedSelectGateProofV1 (exact_OpenCommonPhysicalSelectGate)
open Paper16AccessibilityMilestoneWrappedJoinedSelectLookupTargetsV1 (SelectLookupReports)
open Paper16AccessibilityMilestoneWrappedJoinedSelectMaskGateTargetsV2
open Paper16AccessibilityMilestoneWrappedJoinedSelectPrefixMaskProofV1 (exact_OpenPhysicalSelectPrefix)
open Paper16AccessibilityMilestoneWrappedJoinedSelectPrefixMaskTargetsV2 (rawSelectPrefixMask)
open Paper16AccessibilityMilestoneWrappedJoinedSelectTypeProofV1 (exact_OpenCommonSelectChosenType)
open Spine (ArrowPrefix)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem labelRename {β : Type} (f ann k bs es : OTerm α) (j : α → β) :
    (labelOutput f ann k bs es).relabel j =
      labelOutput (f.relabel j) (ann.relabel j) (k.relabel j) (bs.relabel j) (es.relabel j) := by
  simp only [labelOutput,packedBodyRename,List.map_cons,List.map_nil,rawConsRename,numeralRename]

private theorem moveLookup {β : Type} (j : α → β) (Δ : List (Formula β))
    (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ)
    {ctx ty q w r p f ann label bs es flag index domains code chosen : OTerm α} {extra : Bool}
    (held : SelectLookupReports B Γ ctx ty q w r p f ann label bs es flag index domains code chosen extra) :
    SelectLookupReports B Δ (ctx.relabel j) (ty.relabel j) (q.relabel j) (w.relabel j) (r.relabel j)
      (p.relabel j) (f.relabel j) (ann.relabel j) (label.relabel j) (bs.relabel j) (es.relabel j)
      (flag.relabel j) (index.relabel j) (domains.relabel j) (code.relabel j) (chosen.relabel j) extra := by
  constructor
  · simpa only [eqnRelabel,labelRename,sucRelabel] using renameInto held.numbered j Δ keep
  · simpa only [eqnRelabel,rawConsRename,packedBodyRename,List.map_cons,List.map_nil,numeralRename] using
      renameInto held.payloadFields j Δ keep
  · cases extra
    · have zero := renameInto held.flagValue j Δ keep
      simpa only [eqnRelabel,zRelabel,Bool.false_eq_true,if_false] using zero
    · obtain ⟨v,positive⟩ := held.flagValue
      refine ⟨v.relabel j,?_⟩
      simpa only [eqnRelabel,sucRelabel] using renameInto positive j Δ keep
  · cases extra <;> simpa only [unaryRename,Bool.false_eq_true,if_false,if_true] using renameInto held.parsed j Δ keep
  · simpa only [programRename,binaryInputsRename] using renameInto held.lookup j Δ keep
  · simpa only [graphRename] using renameInto held.member j Δ keep
  · simpa only [programRename,fiveInputsRename] using renameInto held.seed j Δ keep

private theorem keepLookup {Δ : List (Formula α)}
    (keep : ∀ f ∈ Γ, f ∈ Δ)
    {ctx ty q w r p f ann label bs es flag index domains code chosen : OTerm α} {extra : Bool}
    (held : SelectLookupReports B Γ ctx ty q w r p f ann label bs es flag index domains code chosen extra) :
    SelectLookupReports B Δ ctx ty q w r p f ann label bs es flag index domains code chosen extra := by
  let lift {g : Formula α} (h : D B Γ g) : D B Δ g := h.map (Derivation.weakening keep)
  constructor
  · exact lift held.numbered
  · exact lift held.payloadFields
  · cases extra
    · exact lift held.flagValue
    · obtain ⟨v,h⟩ := held.flagValue
      exact ⟨v,lift h⟩
  · exact lift held.parsed
  · exact lift held.lookup
  · exact lift held.member
  · exact lift held.seed

set_option maxHeartbeats 1200000 in
theorem exact_OpenCommonMaskedSelectGate : OpenCommonMaskedSelectGate := by
  intro S K F Decl DA R TV HV fallback s Pl Tg base V Va H Pex X baseM C Q Base E L cv i
    closed decl headers ranks A fuel scalarEq typing α Γ ctx ty q w r payload f ann label bs es flag index
    actualDomains code chosen src extra B Gc Qc Hraw xs origin envelope scope sourceTyped sourceLeast targetTyped mask
  let Ann := annType F Decl
  let goal := programGraph (compiledSelect i L Gc K Qc Hraw) (suc z) xs
  let node := labelOutput f ann (suc label) bs es
  have packed : D B Γ (windowAt Q ctx ty node) :=
    inputsTransport Q (suc z) ![ctx,ty,q] ![ctx,ty,node]
      (fun j => Fin.cases ⟨refl ctx⟩ (Fin.cases ⟨refl ty⟩
        (Fin.cases origin.numbered (fun n => Fin.elim0 n))) j) sourceTyped
  have lexical := exact_CoherentWindowErasure s F Decl DA R HV V TV baseM
    (lexicalFormer s F Decl DA R TV HV) (exact_UnitAuxSyntaxHeaders V TV headers)
    B α Γ ctx ty node packed
  have sourceType : D B Γ (eqn ty ann) := by
    apply exact_OpenLexicalTypedNumberedSource s F Decl DA R TV HV B α Γ ctx f ann (suc label) bs es ty
      (eqn ty ann) lexical
    intro β j Δ _ _ _ stated _ _ _ _ _
    rw [eqnRelabel]
    exact stated
  apply exact_OpenSelectChosenWindowLeast S K F Decl DA R TV HV fallback decl headers B α Γ
    ctx ty q w r payload f ann label bs es flag index actualDomains code chosen extra goal sourceTyped origin
  intro β j Δ selectedTy k keep _ typed least
  let c := ctx.relabel j
  let t := ty.relabel j
  let a := q.relabel j
  let cert := w.relabel j
  let b := r.relabel j
  let p := payload.relabel j
  let seed := chosen.relabel j
  let src' := src.relabel j
  let next := programGraph (compiledSelect i L Gc K Qc Hraw) (suc z) ![c,t,a,cert,b]
  have actual := moveLookup j Δ keep origin
  obtain ⟨annotation,listed⟩ := exact_OpenCommonSelectChosenType S K F Decl DA R TV HV fallback headers
    B β Δ c selectedTy seed typed
  have checked : D B Δ (programGraph (rawSelectPrefixMask Ann K) (suc z) ![a,p,b]) := by
    simpa only [Ann,programRename,tripleInputsRename,sucRelabel,zRelabel] using renameInto mask j Δ keep
  simp only [goal,programRename,fiveInputsRename,sucRelabel,zRelabel,xs]
  apply exact_OpenPhysicalSelectPrefix Ann K B β Δ c t a cert b p (f.relabel j) (ann.relabel j) (label.relabel j)
    (bs.relabel j) (es.relabel j) (flag.relabel j) (index.relabel j) (actualDomains.relabel j) (code.relabel j)
    seed selectedTy extra next actual annotation listed checked
  intro domains τ route Θ stay childType rootType slotTypes result
  let lift {g : Formula β} (h : D B Δ g) : D B Θ g := h.map (Derivation.weakening stay)
  let chosenCode : OTerm β := numeral (encodeTy (ArrowPrefix domains τ))
  have before : D B Θ (eqn t (numeral (encodeTy τ))) := by
    have stamped := renameInto sourceType j Δ keep
    rw [eqnRelabel] at stamped
    exact ⟨trans (Classical.choice (lift stamped)) (Classical.choice rootType)⟩
  have selectedWindow : D B Θ (windowAt Q c chosenCode seed) :=
    inputsTransport Q (suc z) ![c,selectedTy,seed] ![c,chosenCode,seed]
      (fun n => Fin.cases ⟨refl c⟩ (Fin.cases childType (Fin.cases ⟨refl seed⟩ (fun r => Fin.elim0 r))) n) (lift typed)
  have selectedLeast : G B Θ L (suc k) ![c,chosenCode,seed] :=
    inputsTransport L (suc k) ![c,selectedTy,seed] ![c,chosenCode,seed]
      (fun n => Fin.cases ⟨refl c⟩ (Fin.cases childType (Fin.cases ⟨refl seed⟩ (fun r => Fin.elim0 r))) n) (lift least)
  have context : G B Θ cv (suc z) ![c] := by
    have seen := renameInto scope j Δ keep
    change D B Δ ((unary cv (suc z) ctx).relabel j) at seen
    simp only [unaryRename,sucRelabel,zRelabel] at seen
    exact lift seen
  have source : G B Θ L (suc src') ![c,t,a] := by
    simpa only [programRename,tripleInputsRename,sucRelabel] using lift (renameInto sourceLeast j Δ keep)
  have target : D B Θ (windowAt Q c t b) := by
    simpa only [windowRename] using lift (renameInto targetTyped j Δ keep)
  have enveloped : D B Θ (eqn cert (rootWitnessTerm p)) := by
    simpa only [eqnRelabel,rootWitnessTerm,rawConsRename,numeralRename,zRelabel] using lift (renameInto envelope j Δ keep)
  exact exact_OpenCommonPhysicalSelectGate S K F Decl DA R TV HV fallback closed decl headers ranks
    A fuel scalarEq typing domains τ β Θ c t a cert b p (f.relabel j) (ann.relabel j) (label.relabel j)
    (bs.relabel j) (es.relabel j) (flag.relabel j) (index.relabel j) (actualDomains.relabel j) (code.relabel j)
    seed src' k extra route (keepLookup stay actual) enveloped context source
    selectedWindow selectedLeast target before slotTypes result

#print axioms exact_OpenCommonMaskedSelectGate

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectMaskGateProofV1
