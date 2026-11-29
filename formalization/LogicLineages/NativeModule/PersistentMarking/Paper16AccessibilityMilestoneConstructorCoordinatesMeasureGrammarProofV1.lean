module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasureGrammarTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasureRowsProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalChosenAuxMeasureCombineOpenProof
import LogicLineages.PersistentMarking.NumberedWindowInternalChosenAuxMeasureObservedSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverArgumentMemoGrammarPlacementProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedGrammarOrdinaryOwnStageProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedGrammarOrdinaryOwnTermPartProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedGrammarWidthSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedGrammarWidthObservationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverLambdaMeasureRowBumpProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverMeasuredDispatchRenameProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

/-! Frozen target SHA-256 `b1552b5adbec50fc1bf975b1ff5fa77dfc08108ea64d7c3ecbeacd3cdd09c34b`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasureGrammarProofV1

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
open NumberedWindowInternalCoverArgumentMemoGrammarPlacementProof (actualArgumentMemoGrammarPlacement)
open NumberedWindowInternalCoverLambdaMeasureRowBumpProof (exact_OpenCoverLambdaBumpPair)
open NumberedWindowInternalCoverLambdaMeasureRowTargets (lambdaBump)
open NumberedWindowInternalCoverMeasuredDispatchRenameProof (keepThrough)
open NumberedWindowInternalCoverSelectedGrammarOrdinaryOwnStageProof
  (exact_OpenSelectedGrammarOrdinaryFromPredecessor)
open NumberedWindowInternalCoverSelectedGrammarOrdinaryOwnTargets (ordinaryKey)
open NumberedWindowInternalCoverSelectedGrammarOrdinaryOwnTermPartProof (ordinaryRename)
open NumberedWindowInternalCoverSelectedGrammarWidthObservationProof (observationCases)
open NumberedWindowInternalCoverSelectedGrammarWidthSyntaxProof (observedRename)
open NumberedWindowInternalCoverSelectedGrammarWidthTargets (observed)
open NumberedWindowInternalFactoredAuxOwnCoverTargets (headsTerm typesTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (inputsRename moveReport rawConsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof (graphRename)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureGrammarTargetsV1
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureRowsProofV1
  (exact_OpenArgsConsMeasure exact_OpenOrdinaryMeasure)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureTargetsV1
  (actualTermMeasure actualArgsMeasure)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

theorem measuredTermRename {β : Type} (F : Program 1) (s : Settings)
    (raw m d w st ts ars : OTerm α) (j : α → β) (Δ : List (Formula β))
    (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ) (data : MeasuredTerm F s B Γ raw m d w st ts ars) :
    MeasuredTerm F s B Δ (raw.relabel j) (m.relabel j) (d.relabel j) (w.relabel j)
      (st.relabel j) (ts.relabel j) (ars.relabel j) := by
  have pair := renameInto data.pair j Δ keep
  rw [pairRename] at pair
  have scope := renameInto data.grammar.observedScope j Δ keep
  simp only [observedRename,headsTerm,typesTerm,numeralRename] at scope
  have hit := renameInto data.grammar.ownKey j Δ keep
  rw [graphRename] at hit
  exact ⟨moveReport j Δ keep _ m raw data.measure,pair,⟨scope,hit⟩⟩

theorem measuredArgsRename {β : Type} (F : Program 1) (s : Settings)
    (raw m d w st ts ars : OTerm α) (j : α → β) (Δ : List (Formula β))
    (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ) (data : MeasuredArgs F s B Γ raw m d w st ts ars) :
    MeasuredArgs F s B Δ (raw.relabel j) (m.relabel j) (d.relabel j) (w.relabel j)
      (st.relabel j) (ts.relabel j) (ars.relabel j) := by
  have pair := renameInto data.pair j Δ keep
  rw [pairRename] at pair
  have scope := renameInto data.grammar.scope j Δ keep
  simp only [observedRename,headsTerm,typesTerm,numeralRename] at scope
  have hit := renameInto data.grammar.hit j Δ keep
  rw [graphRename] at hit
  exact ⟨moveReport j Δ keep _ m raw data.measure,pair,⟨scope,hit⟩⟩

private theorem atArgumentWidth (F : Program 1) (s : Settings)
    (h t p mh dh wh hs hts has mt dt wt ts tts tas w : OTerm α) (goal : Formula α)
    (head : MeasuredTerm F s B Γ h mh dh wh hs hts has)
    (tail : MeasuredArgs F s B Γ t mt dt wt ts tts tas)
    (measure : D B Γ (unary (actualArgsMeasure F) p (rawCons h t)))
    (bounds : D B Γ (boundReport p dh dt wh wt w))
    (use : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (state terms args : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      MeasuredArgs F s B Δ (rawCons (h.relabel j) (t.relabel j)) (p.relabel j)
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
  have tail' := measuredArgsRename F s t mt dt wt ts tts tas j' Ξ all tail
  have prior := renameInto before k Ξ retain
  simp only [observedRename,d,headsTerm,typesTerm,numeralRename,addRelabel,Term.relabel_relabel] at prior
  simp only [headsTerm,typesTerm,numeralRename,sucRelabel,addRelabel,Term.relabel_relabel] at after
  have read := moveReport j' Ξ all _ p (rawCons h t) measure
  rw [rawConsRename] at read
  have bound := renameInto bounds j' Ξ all
  simp only [boundReport,conjunctionRename,pairRename,orderRename,sucRelabel,addRelabel] at bound
  have placed := actualArgumentMemoGrammarPlacement s (h.relabel j') (t.relabel j') (p.relabel j')
    (dh.relabel j') (wh.relabel j') (dt.relabel j') (wt.relabel j') (w.relabel j')
    (hs.relabel j') (hts.relabel j') (has.relabel j') (ts.relabel j') (tts.relabel j') (tas.relabel j')
    (mid.relabel k) (mterms.relabel k) (margs.relabel k) out terms args
    head'.grammar tail'.grammar bound prior after
  rw [formulaRelabelComposition j k goal]
  exact use γ j' Ξ out terms args all ⟨read,bound.map Derivation.conjunctionLeft,placed⟩

theorem exact_OpenArgsConsGrammar : OpenArgsConsGrammar := by
  intro F s B α Γ h t mh dh wh hs hts has mt dt wt ts tts tas goal head tail use
  apply programCases chosenCombine ![mh,mt] goal
  intro β j Δ p keep combined
  rw [binaryInputsRename] at combined
  let H := h.relabel j
  let T := t.relabel j
  let MH := mh.relabel j
  let MT := mt.relabel j
  let DH := dh.relabel j
  let DT := dt.relabel j
  let WH := wh.relabel j
  let WT := wt.relabel j
  have head' := measuredTermRename F s h mh dh wh hs hts has j Δ keep head
  have tail' := measuredArgsRename F s t mt dt wt ts tts tas j Δ keep tail
  have emitted := exact_OpenArgsConsMeasure F B β Δ H T MH MT p head'.measure tail'.measure combined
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
  have report := moveReport k Ξ retain _ p (rawCons H T) emitted
  rw [rawConsRename] at report
  have paid : D B Ξ ((goal.relabel j).relabel k) := by
    apply atArgumentWidth F s (H.relabel k) (T.relabel k) (p.relabel k) (MH.relabel k)
      (DH.relabel k) (WH.relabel k) ((hs.relabel j).relabel k) ((hts.relabel j).relabel k)
      ((has.relabel j).relabel k) (MT.relabel k) (DT.relabel k) (WT.relabel k)
      ((ts.relabel j).relabel k) ((tts.relabel j).relabel k) ((tas.relabel j).relabel k) w _
      (measuredTermRename F s _ _ _ _ _ _ _ k Ξ retain head')
      (measuredArgsRename F s _ _ _ _ _ _ _ k Ξ retain tail') report bound
    intro γ l Ω state terms args stay row
    have first := keepThrough j k keep retain
    have total := keepThrough (k ∘ j) l first stay
    simp only [formulaRelabelComposition,Function.comp_assoc]
    simp only [Term.relabel_relabel,Function.comp_assoc,H,T,DH,DT] at row
    exact use γ (l ∘ k ∘ j) Ω (p.relabel (l ∘ k)) (suc (add (dh.relabel (l ∘ k ∘ j)) (dt.relabel (l ∘ k ∘ j))))
      (w.relabel l) state terms args
      (by simpa only [Function.comp_assoc] using total) row
  obtain ⟨done⟩ := paid
  exact ⟨Derivation.existentialElimination existsBound done⟩

theorem exact_OpenOrdinaryGrammar : OpenOrdinaryGrammar := by
  intro F s B α Γ h a m d w state terms args goal head input use
  apply programCases lambdaBump ![m] goal
  intro β j Δ out keep bumped
  rw [inputsRename] at bumped
  have child := measuredArgsRename F s a m d w state terms args j Δ keep input
  have measured := exact_OpenOrdinaryMeasure F B β Δ (h.relabel j) (a.relabel j) (m.relabel j)
    out child.measure bumped
  have pair := exact_OpenCoverLambdaBumpPair B β Δ out (m.relabel j) (d.relabel j) (w.relabel j)
    child.pair bumped
  apply observationCases (suc (d.relabel j)) (headsTerm s β) (typesTerm s β) (w.relabel j)
    (goal.relabel j)
  intro γ k Ξ next ts ars retain after
  let whole := k ∘ j
  have keeps := keepThrough j k keep retain
  have head' := renameInto head whole Ξ keeps
  simp only [graphRename,headsTerm,numeralRename] at head'
  have child' := measuredArgsRename F s a m d w state terms args whole Ξ keeps input
  simp only [sucRelabel,numeralRename,headsTerm,typesTerm,Term.relabel_relabel] at after
  have hit := exact_OpenSelectedGrammarOrdinaryFromPredecessor B γ Ξ (d.relabel whole)
    (headsTerm s γ) (typesTerm s γ) (w.relabel whole) (state.relabel whole)
    (terms.relabel whole) (args.relabel whole) next ts ars (h.relabel whole) (a.relabel whole)
    child'.grammar.scope after head' child'.grammar.hit
  have m' := moveReport k Ξ retain _ out (ordinaryKey (h.relabel j) (a.relabel j)) measured
  simp only [ordinaryRename,Term.relabel_relabel] at m'
  have pair' := renameInto pair k Ξ retain
  simp only [pairRename,sucRelabel,Term.relabel_relabel] at pair'
  rw [formulaRelabelComposition j k goal]
  exact use γ whole Ξ (out.relabel k) (suc (d.relabel whole)) (w.relabel whole) next ts ars
    keeps ⟨m',pair',⟨after,hit⟩⟩

#print axioms measuredTermRename
#print axioms measuredArgsRename
#print axioms exact_OpenArgsConsGrammar
#print axioms exact_OpenOrdinaryGrammar

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasureGrammarProofV1
