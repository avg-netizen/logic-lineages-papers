module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectPreparedDispatchTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectSourceParseProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectTapeProbeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectMappedLookupProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLambdaPrefixScopeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSyntaxMemoWindowSoundProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.GuardedSourceSyntaxProof

/-! The mapped sparse witness dispatch uses explicit object programs. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectPreparedDispatchProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm congSuc)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn z suc eqnRelabel zRelabel sucRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowFieldAlgorithm (pack)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalAuxWindowOpenTargets (windowGraph)

open NumberedWindowInternalLiteralLambdaPrefixScopeProof (fiveInputsRename)

open NumberedWindowInternalLiteralRootDispatchOpenProof (bit)

open NumberedWindowInternalLiteralSyntaxMemoWindowSoundProof (windowRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody rawConsRename)

open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneSharedExchangeSelectPreparedDispatchTargetsV1
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneSharedExchangeSelectMappedLookupProofV1 (exact_OpenPreparedSelectMatrixReplay)
open Paper16AccessibilityMilestoneSharedExchangeSelectSourceParseProofV1 (moveSelectTapeShape)

open Paper16AccessibilityMilestoneSharedExchangeSelectTapeProbesTargetsV1 (SelectTapeShape)
open Paper16AccessibilityMilestoneSharedExchangeSelectTapeProbeProofV1 (exact_RetapeSelectFlag)

open Paper16AccessibilityMilestoneSharedExchangeTransparentSelectTargetsV2 (rawSelectFlag)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1 (exchangeImageColumnTape exchangeImagePairEqual)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)
open Paper16AccessibilityMilestoneWrappedJoinedSelectPrefixTermsTargetsV1 (rawSelectPrefixTerm)

open SourceComputabilityFormulaSupportProof (numeral)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α β : Type} {Γ : List (Formula α)}

private theorem moveWindow (Q : Program 3) (ctx t t' q q' : OTerm α)
    (typ : D B Γ (eqn t t')) (raw : D B Γ (eqn q q'))
    (held : D B Γ (windowAt Q ctx t q)) :
    D B Γ (windowAt Q ctx t' q') :=
  inputsTransport Q (suc z) ![ctx,t,q] ![ctx,t',q']
    (fun i => Fin.cases ⟨refl _⟩ (Fin.cases typ (Fin.cases raw (fun n => Fin.elim0 n))) i) held

private theorem renameWindow (Q : Program 3) (ctx ty q : OTerm α) (j : α → β) (Δ : List (Formula β))
    (keep : ∀ p ∈ Γ, p.relabel j ∈ Δ) (held : D B Γ (windowAt Q ctx ty q)) :
    D B Δ (windowAt Q (ctx.relabel j) (ty.relabel j) (q.relabel j)) := by
  change D B Γ (windowGraph Q ctx ty q) at held
  change D B Δ (windowGraph Q (ctx.relabel j) (ty.relabel j) (q.relabel j))
  simpa only [windowRename] using renameInto held j Δ keep

theorem selectWitnessCongr (p q : OTerm α) (h : D B Γ (eqn p q)) :
    D B Γ (eqn (rootWitnessTerm p) (rootWitnessTerm q)) := by
  have inner := (exchangeImagePairEqual p z q z h ⟨refl _⟩).map congSuc
  exact (exchangeImagePairEqual z (rawCons p z) z (rawCons q z) ⟨refl _⟩ inner).map congSuc

theorem selectWitnessRename (p : OTerm α) (j : α → β) :
    (rootWitnessTerm p).relabel j = rootWitnessTerm (p.relabel j) := by
  simp only [rootWitnessTerm,rawConsRename,zRelabel]

set_option maxHeartbeats 1100000 in
theorem exact_OpenSelectPreparedDispatch : OpenSelectPreparedDispatch := by
  intro K Q Wrapped B pointwise M domains τ α Γ
    input depth targetCtx ty q payload r left right f ann label bs es flag index types code picked tail extra
    listed shape typeEq owner domainEq dstShape flagOK srcParse srcDrop srcLookup srcMember matrixLeft matrixRight leftQ rightQ
  let q₀ := labelOutput f ann (suc label) bs es
  let r₀ := rawSelectPrefixTerm f label bs es τ picked domains
  let goal := programGraph Wrapped (suc z) ![targetCtx,ty,left,rootWitnessTerm payload,right]
  have src := exchangeImageColumnTape true M input depth q q₀ left shape.numbered matrixLeft
  have dst := exchangeImageColumnTape true M input depth r r₀ right dstShape matrixRight
  apply exact_OpenPreparedSelectMatrixReplay M domains τ B α Γ input depth index picked f ann label bs es
    code tail left right extra goal src dst srcParse srcDrop srcLookup srcMember
  intro β j Δ mappedBs mappedEs decoded suffix image keep eqL eqR atImage
  let ctx := targetCtx.relabel j
  let t := ty.relabel j
  let c : OTerm β := numeral (encodeTy τ)
  let h := f.relabel j
  let own := ann.relabel j
  let k := label.relabel j
  let fl := flag.relabel j
  let ix := index.relabel j
  let ds := types.relabel j
  let q' := labelOutput h own (suc k) mappedBs mappedEs
  let p' := rawCons (numeral 2) (packedBody [fl,ix,ds])
  let r' := right.relabel j
  let w' := rootWitnessTerm p'
  have moved := moveSelectTapeShape q payload f ann label bs es flag index types extra j Δ keep shape
  have tEq : D B Δ (eqn t c) := by
    simpa only [eqnRelabel,numeralRename,t,c] using renameInto typeEq j Δ keep
  have ownEq : D B Δ (eqn own c) := by
    simpa only [eqnRelabel,numeralRename,own,c] using renameInto owner j Δ keep
  have domainAt : D B Δ (eqn ds (numeral (pack (domains.map encodeTy)))) := by
    simpa only [eqnRelabel,numeralRename,ds] using renameInto domainEq j Δ keep
  have fromQ := moveWindow Q ctx t t (left.relabel j) q' ⟨refl _⟩ eqL
    (renameWindow Q targetCtx ty left j Δ keep leftQ)
  have rightAt := renameWindow Q targetCtx ty right j Δ keep rightQ
  have retained : D B Δ (bit rawSelectFlag ![q.relabel j,payload.relabel j,r.relabel j]) := by
    simpa only [bit,programRename,tripleInputsRename,sucRelabel,zRelabel] using renameInto flagOK j Δ keep
  have flagAtOrig := exact_RetapeSelectFlag B β Δ (q.relabel j) (r.relabel j) q' r'
    (payload.relabel j) fl ix ds moved.payloadFields retained
  have flagAt : D B Δ (bit rawSelectFlag ![q',p',r']) := by
    apply inputsTransport rawSelectFlag (suc z) ![q',payload.relabel j,r'] ![q',p',r'] _ flagAtOrig
    intro n
    exact Fin.cases ⟨refl _⟩
      (Fin.cases moved.payloadFields (Fin.cases ⟨refl _⟩ (fun k => Fin.elim0 k))) n
  have accepted : G B Δ Wrapped (suc z) ![ctx,t,q',w',r'] :=
    pointwise M domains τ β Δ (input.relabel j) (depth.relabel j) ctx t r' h own k mappedBs mappedEs
      fl ix ds decoded suffix (picked.relabel j) image extra listed moved.flagValue tEq ownEq domainAt
      eqR flagAt atImage fromQ rightAt
  have restored : G B Δ Wrapped (suc z) ![ctx,t,left.relabel j,rootWitnessTerm (payload.relabel j),r'] := by
    apply inputsTransport Wrapped (suc z) ![ctx,t,q',w',r']
      ![ctx,t,left.relabel j,rootWitnessTerm (payload.relabel j),r'] _ accepted
    intro n
    exact Fin.cases ⟨refl _⟩ (Fin.cases ⟨refl _⟩ (Fin.cases (eqL.map symm)
      (Fin.cases (selectWitnessCongr p' (payload.relabel j) (moved.payloadFields.map symm))
        (Fin.cases ⟨refl _⟩ (fun k => Fin.elim0 k))))) n
  simpa only [goal,programRename,fiveInputsRename,sucRelabel,zRelabel,selectWitnessRename,ctx,t,r'] using restored

#print axioms selectWitnessCongr
#print axioms selectWitnessRename
#print axioms exact_OpenSelectPreparedDispatch

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectPreparedDispatchProofV1
