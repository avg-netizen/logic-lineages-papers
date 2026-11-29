module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasureApplicationsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasureRowsProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalChosenAuxMeasureCombineOpenProof
import LogicLineages.PersistentMarking.NumberedWindowInternalChosenAuxMeasureObservedSyntaxProof
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasureGrammarProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedGrammarAuxParentProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseApplicationOutputCoreReportSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedGrammarLambdaOwnStageProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedGrammarLambdaOwnTermPartProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedGrammarWidthSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedGrammarWidthObservationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverLambdaMeasureRowBumpProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverMeasuredDispatchRenameProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

/-! Frozen target SHA-256 `0b87a3cda667ed7c07e45f5df1e9c40e09a6407d65c8579d76503144902cf43c`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasureApplicationsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalAdditionLawsProof (add)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalOriginalOrderSyntaxProof (addRelabel orderRename)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalRecursionGraphStepSyntaxProof (conjunctionRename)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc sucRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalChosenAuxMeasureCombine (chosenCombine)
open NumberedWindowInternalChosenAuxMeasureCombineOpenProof (exact_OpenChosenAuxMeasureCombine)
open NumberedWindowInternalChosenAuxMeasureCombineOpenTargets (codePair boundBody boundReport)
open NumberedWindowInternalChosenAuxMeasureObservedSyntaxProof (pairRename)
open NumberedWindowInternalCoverSelectedGrammarAuxParentProof (exact_OpenSelectedGrammarAuxParent)
open NumberedWindowInternalSparseApplicationOutputCoreReportSyntaxProof (auxiliaryRename)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open NumberedWindowInternalCoverLambdaMeasureRowBumpProof (exact_OpenCoverLambdaBumpPair)
open NumberedWindowInternalCoverLambdaMeasureRowTargets (lambdaBump)
open NumberedWindowInternalCoverMeasuredDispatchRenameProof (keepThrough)
open NumberedWindowInternalCoverSelectedGrammarLambdaOwnStageProof
  (exact_OpenSelectedGrammarLambdaFromPredecessor)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalCoverSelectedGrammarLambdaOwnTermPartProof (lambdaRename)
open NumberedWindowInternalCoverSelectedGrammarWidthObservationProof (observationCases)
open NumberedWindowInternalCoverSelectedGrammarWidthSyntaxProof (observedRename)
open NumberedWindowInternalCoverSelectedGrammarWidthTargets (observed)
open NumberedWindowInternalFactoredAuxOwnCoverTargets (headsTerm typesTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (inputsRename moveReport)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof (graphRename)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureGrammarTargetsV1
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureApplicationsTargetsV1
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureGrammarProofV1 (measuredTermRename)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureRowsProofV1
  (exact_OpenAuxMeasure exact_OpenLambdaMeasure)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureTargetsV1
  (actualTermMeasure)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem atAuxiliaryWidth (F : Program 1) (s : Settings)
    (dom cod h t p mh dh wh hs hts has mt dt wt ts tts tas w : OTerm α) (goal : Formula α)
    (domMember : D B Γ (memberGraph (typesTerm s α) dom))
    (codMember : D B Γ (memberGraph (typesTerm s α) cod))
    (head : MeasuredTerm F s B Γ h mh dh wh hs hts has)
    (tail : MeasuredTerm F s B Γ t mt dt wt ts tts tas)
    (measure : D B Γ (unary (actualTermMeasure F) p (auxiliaryTerm dom cod h t)))
    (bounds : D B Γ (boundReport p dh dt wh wt w))
    (use : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (state terms args : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      MeasuredTerm F s B Δ (auxiliaryTerm (dom.relabel j) (cod.relabel j) (h.relabel j) (t.relabel j)) (p.relabel j)
        (suc (add (dh.relabel j) (dt.relabel j))) (w.relabel j) state terms args →
      D B Δ (goal.relabel j)) : D B Γ goal := by
  let d := add dh dt
  apply observationCases d (headsTerm s α) (typesTerm s α) w goal
  intro β j Δ mid mterms margs keep before
  apply observationCases (suc (add (dh.relabel j) (dt.relabel j))) (headsTerm s β) (typesTerm s β)
    (w.relabel j) (goal.relabel j)
  intro γ k Ξ out terms args retain after
  let j' := k ∘ j
  have all := keepThrough j k keep retain
  have head' := measuredTermRename F s h mh dh wh hs hts has j' Ξ all head
  have tail' := measuredTermRename F s t mt dt wt ts tts tas j' Ξ all tail
  have prior := renameInto before k Ξ retain
  simp only [observedRename,d,headsTerm,typesTerm,numeralRename,addRelabel,Term.relabel_relabel] at prior
  simp only [headsTerm,typesTerm,numeralRename,sucRelabel,addRelabel,Term.relabel_relabel] at after
  have read := moveReport j' Ξ all _ p (auxiliaryTerm dom cod h t) measure
  rw [auxiliaryRename] at read
  have bound := renameInto bounds j' Ξ all
  simp only [boundReport,conjunctionRename,pairRename,orderRename,sucRelabel,addRelabel] at bound
  have dom' := renameInto domMember j' Ξ all
  have cod' := renameInto codMember j' Ξ all
  simp only [graphRename,typesTerm,numeralRename] at dom' cod'
  obtain ⟨b⟩ := bound
  have depth := Derivation.conjunctionLeft (Derivation.conjunctionRight b)
  have widths := Derivation.conjunctionRight (Derivation.conjunctionRight b)
  have placed := exact_OpenSelectedGrammarAuxParent B γ Ξ (add (dh.relabel j') (dt.relabel j'))
    (headsTerm s γ) (typesTerm s γ) (w.relabel j')
    (dh.relabel j') (wh.relabel j') (dt.relabel j') (wt.relabel j')
    (hs.relabel j') (hts.relabel j') (has.relabel j') (ts.relabel j') (tts.relabel j') (tas.relabel j')
    (mid.relabel k) (mterms.relabel k) (margs.relabel k) out terms args
    (dom.relabel j') (cod.relabel j') (h.relabel j') (t.relabel j')
    head'.grammar.observedScope tail'.grammar.observedScope head'.grammar.ownKey tail'.grammar.ownKey
    ⟨Derivation.conjunctionLeft depth⟩ ⟨Derivation.conjunctionLeft widths⟩
    ⟨Derivation.conjunctionRight depth⟩ ⟨Derivation.conjunctionRight widths⟩ prior after dom' cod'
  rw [formulaRelabelComposition j k goal]
  exact use γ j' Ξ out terms args all ⟨read,⟨Derivation.conjunctionLeft b⟩,⟨after,placed⟩⟩

theorem exact_OpenAuxiliaryGrammar : OpenAuxiliaryGrammar := by
  intro F s B α Γ dom cod h t mh dh wh hs hts has mt dt wt ts tts tas goal domMember codMember head tail use
  apply programCases chosenCombine ![mh,mt] goal
  intro β j Δ p keep combined
  rw [binaryInputsRename] at combined
  let D₀ := dom.relabel j
  let C₀ := cod.relabel j
  let H := h.relabel j
  let T := t.relabel j
  let MH := mh.relabel j
  let MT := mt.relabel j
  let DH := dh.relabel j
  let DT := dt.relabel j
  let WH := wh.relabel j
  let WT := wt.relabel j
  have head' := measuredTermRename F s h mh dh wh hs hts has j Δ keep head
  have tail' := measuredTermRename F s t mt dt wt ts tts tas j Δ keep tail
  have emitted := exact_OpenAuxMeasure F B β Δ D₀ C₀ H T MH MT p head'.measure tail'.measure combined
  obtain ⟨existsBound⟩ := exact_OpenChosenAuxMeasureCombine B β Δ p MH MT DH DT WH WT
    head'.pair tail'.pair combined
  let k : β → β ⊕ Fin 1 := Sum.inl
  let Row := boundBody p DH DT WH WT
  let Ξ := Row :: Δ.map weaken
  let w : OTerm (β ⊕ Fin 1) := .var (.inr 0)
  have retain (f : Formula β) (hf : f ∈ Δ) : f.relabel k ∈ Ξ :=
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f,hf,rfl⟩)
  have bound : D B Ξ (boundReport (p.relabel k) (DH.relabel k) (DT.relabel k)
      (WH.relabel k) (WT.relabel k) w) :=
    ⟨Derivation.hypothesis List.mem_cons_self⟩
  have report := moveReport k Ξ retain _ p (auxiliaryTerm D₀ C₀ H T) emitted
  rw [auxiliaryRename] at report
  have first := keepThrough j k keep retain
  have dw := renameInto domMember (k ∘ j) Ξ first
  have cw := renameInto codMember (k ∘ j) Ξ first
  simp only [graphRename,typesTerm,numeralRename] at dw cw
  have domSeen : D B Ξ (memberGraph (typesTerm s (β ⊕ Fin 1)) (D₀.relabel k)) := by
    simpa only [D₀,Term.relabel_relabel] using dw
  have codSeen : D B Ξ (memberGraph (typesTerm s (β ⊕ Fin 1)) (C₀.relabel k)) := by
    simpa only [C₀,Term.relabel_relabel] using cw
  have paid : D B Ξ ((goal.relabel j).relabel k) := by
    apply atAuxiliaryWidth F s (D₀.relabel k) (C₀.relabel k) (H.relabel k) (T.relabel k) (p.relabel k) (MH.relabel k)
      (DH.relabel k) (WH.relabel k) ((hs.relabel j).relabel k) ((hts.relabel j).relabel k)
      ((has.relabel j).relabel k) (MT.relabel k) (DT.relabel k) (WT.relabel k)
      ((ts.relabel j).relabel k) ((tts.relabel j).relabel k) ((tas.relabel j).relabel k) w _ domSeen codSeen
      (measuredTermRename F s _ _ _ _ _ _ _ k Ξ retain head')
      (measuredTermRename F s _ _ _ _ _ _ _ k Ξ retain tail') report bound
    intro γ l Ω state terms args stay row
    have total := keepThrough (k ∘ j) l first stay
    simp only [formulaRelabelComposition,Function.comp_assoc]
    simp only [Term.relabel_relabel,Function.comp_assoc,D₀,C₀,H,T,DH,DT] at row
    exact use γ (l ∘ k ∘ j) Ω (p.relabel (l ∘ k)) (suc (add (dh.relabel (l ∘ k ∘ j)) (dt.relabel (l ∘ k ∘ j))))
      (w.relabel l) state terms args
      (by simpa only [Function.comp_assoc] using total) row
  obtain ⟨done⟩ := paid
  exact ⟨Derivation.existentialElimination existsBound done⟩

theorem exact_OpenLambdaGrammar : OpenLambdaGrammar := by
  intro F s B α Γ h a m d w state terms args goal head input use
  apply programCases lambdaBump ![m] goal
  intro β j Δ out keep bumped
  rw [inputsRename] at bumped
  have child := measuredTermRename F s a m d w state terms args j Δ keep input
  have measured := exact_OpenLambdaMeasure F B β Δ (h.relabel j) (a.relabel j) (m.relabel j)
    out child.measure bumped
  have pair := exact_OpenCoverLambdaBumpPair B β Δ out (m.relabel j) (d.relabel j) (w.relabel j)
    child.pair bumped
  apply observationCases (suc (d.relabel j)) (headsTerm s β) (typesTerm s β) (w.relabel j)
    (goal.relabel j)
  intro γ k Ξ next ts ars retain after
  let whole := k ∘ j
  have keeps := keepThrough j k keep retain
  have head' := renameInto head whole Ξ keeps
  simp only [graphRename,typesTerm,numeralRename] at head'
  have child' := measuredTermRename F s a m d w state terms args whole Ξ keeps input
  simp only [sucRelabel,numeralRename,headsTerm,typesTerm,Term.relabel_relabel] at after
  have hit := exact_OpenSelectedGrammarLambdaFromPredecessor B γ Ξ (d.relabel whole)
    (headsTerm s γ) (typesTerm s γ) (w.relabel whole) (state.relabel whole)
    (terms.relabel whole) (args.relabel whole) next ts ars (h.relabel whole) (a.relabel whole)
    child'.grammar.observedScope after head' child'.grammar.ownKey
  have m' := moveReport k Ξ retain _ out (lambdaTerm (h.relabel j) (a.relabel j)) measured
  simp only [lambdaRename,Term.relabel_relabel] at m'
  have pair' := renameInto pair k Ξ retain
  simp only [pairRename,sucRelabel,Term.relabel_relabel] at pair'
  rw [formulaRelabelComposition j k goal]
  exact use γ whole Ξ (out.relabel k) (suc (d.relabel whole)) (w.relabel whole) next ts ars
    keeps ⟨m',pair',⟨after,hit⟩⟩

#print axioms exact_OpenAuxiliaryGrammar
#print axioms exact_OpenLambdaGrammar

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasureApplicationsProofV1
