module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsDirectReplayTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalDirectCoreEnvelopeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalDirectCoreIntroProof
import LogicLineages.PersistentMarking.NumberedWindowInternalDirectInsertedIntroProof
import LogicLineages.PersistentMarking.NumberedWindowInternalDirectInsertedRowCasesProof
import LogicLineages.PersistentMarking.NumberedWindowInternalDirectInsertedScanOpenProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionEqualityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListInductionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationValidityStackAppendSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsDirectReplayProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchElim)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionRecover constantZeroValue)
open ID1Completion.InternalAdditionLawsProof (impSubst)
open ID1Completion.InternalApplicationCertificateConstructors (graph2)
open ID1Completion.InternalApplicationValidityStackAppendSyntaxProof (graph2Subst)
open ID1Completion.InternalClosedProgramsBindingProof (actualFiniteUniversalIntroduction)
open ID1Completion.InternalControlGraphSupportProof
  (compositionValue programRename projectionValue valueUnique equalEqn)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionEqualityProof (graphInputTransport)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open ID1Completion.InternalListInduction (atCode atIndex constructors constructorBody)
open ID1Completion.InternalListInductionProof (actualOriginalListInductionAtCode)
open ID1Completion.InternalRawListRecursion (recGraph)
open ID1Completion.InternalRawListRecursionSyntaxProof (programSubst consTermSubst emptySubst)
open ID1Completion.InternalSourceIntroductionSyntaxProof (formulaRelabelAsSubst termRelabelAsSubst)
open ID1Completion.InternalSourceInversionSupportProof (onEquality)
open ID1Completion.InternalTagArithmeticSyntaxProof
  (eqn emb suc z bindEmbedding liftBind varBind sucRelabel zRelabel sucSubst zSubst)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm sucNeZeroApply)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalDirectCoreTargets (dCore)
open NumberedWindowInternalDirectCoreEnvelopeProof (exact_OpenDCore)
open NumberedWindowInternalDirectCoreIntroProof (exact_OriginalDCoreFromCut)
open NumberedWindowInternalDirectInsertedIntroProof
  (exact_OriginalInsertedRowIntro exact_OriginalScanConsIntro exact_OriginalRawScanIntro)
open NumberedWindowInternalDirectInsertedRowCases (exactOpenInsertedRowCases)
open NumberedWindowInternalDirectInsertedRowTargets (poolReady parseRemoved oneTerm insertedRow)
open NumberedWindowInternalDirectInsertedScan (exactOpenScanNil exactOpenScanCons exactOpenScanParser)
open NumberedWindowInternalDirectInsertedScanTargets
open NumberedWindowInternalDirectWitnessEnvelopeTargets (tripleTerm)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeProof (optionGraphCases)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename tripleInputsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (inputsRename)
open Paper16AccessibilityMilestoneConstructorRuleRowsDirectReplayTargetsV1
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andI andL andR hyp impI mp wk)

attribute [local irreducible] programGraph

variable {B : Positive (Fin 1)} {α β : Type} {Γ : List (Formula α)}

private theorem loopSubst (p : Program 3) (code removed : OTerm α) (σ : α → OTerm β) :
    (loopAccept p code removed).subst (fun a => emb (σ a)) =
      loopAccept p (code.subst σ) (removed.subst σ) := by
  have loopGraph2 {X : Type} (c r : OTerm X) :
      loopAccept p c r = graph2 (scanLoop p) oneTerm c r := by
    have one : (![r] : Fin 1 → OTerm X) = Fin.cons r Fin.elim0 := by
      funext j
      exact Fin.cases rfl (fun i => Fin.elim0 i) j
    unfold loopAccept recGraph
    rw [one] <;> rfl
  simp only [loopGraph2,graph2Subst,oneTerm,sucSubst,zSubst]

private theorem rowSubst (p q : Program 3) (code removed : OTerm α) (σ : α → OTerm β) :
    (replayRow p q code removed).subst (fun a => emb (σ a)) =
      replayRow p q (code.subst σ) (removed.subst σ) := by
  simp only [replayRow,impSubst,loopSubst]

private theorem rowAtCode (p q : Program 3) (removed code : OTerm α) :
    atCode (replayMotive p q removed) code = replayRow p q code removed := by
  rw [atCode,instantiate,bindEmbedding,replayMotive,rowSubst]
  simp only [liftBind,varBind]

private theorem rowAtIndex (p q : Program 3) (removed : OTerm α) (idx : Fin 3) :
    atIndex (replayMotive p q removed) idx =
      replayRow p q (.var (.inr idx)) (removed.relabel Sum.inl) := by
  rw [atIndex,replayMotive,formulaRelabelAsSubst]
  let j : α ⊕ Fin 1 → α ⊕ Fin 3 := Sum.elim Sum.inl (fun _ => Sum.inr idx)
  change (replayRow p q _ _).subst (fun a => emb (.var (j a))) = _
  rw [rowSubst]
  simp only [← termRelabelAsSubst,Term.relabel_relabel,Term.relabel,j] <;> rfl

private theorem sameLast (p : Program 2) (out x y other : OTerm α)
    (same : D B Γ (eqn y other))
    (held : D B Γ (programGraph p out ![x,y])) :
    D B Γ (programGraph p out ![x,other]) := by
  unfold programGraph at held ⊢
  apply graphInputTransport B α 2 Γ _ out ![x,y] ![x,other] _ held
  intro k
  rw [onEquality]
  exact Fin.cases ⟨refl x⟩ (Fin.cases same (fun j => Fin.elim0 j)) k

private theorem replayInsert (p q : Program 3) (positive : OpenPositiveImplication p q)
    (row removed : OTerm α) (held : D B Γ (rowAccept p row removed)) :
    D B Γ (rowAccept q row removed) := by
  apply exactOpenInsertedRowCases p B α Γ removed row (rowAccept q row removed) held
  intro γ j Δ decoded target dom cert _ reports
  simp only [rowAccept,programRename,binaryInputsRename,oneTerm,sucRelabel,zRelabel]
  have e := andL reports.original
  rw [equalEqn] at e
  obtain ⟨eq⟩ := e
  have mapped := positive B γ Δ dom cert target (andR (andR reports.original))
  have selected := exact_OriginalInsertedRowIntro q (removed.relabel j) decoded target dom cert
    reports.parsed (andL (andR reports.original)) mapped
  exact sameLast (insertedRow q) (suc z) (removed.relabel j)
    (tripleTerm 4 target dom cert) (row.relabel j) ⟨symm eq⟩ selected

private theorem replayCons (p q : Program 3) (positive : OpenPositiveImplication p q)
    (code h t removed : OTerm α)
    (cell : D B Γ (consGraph code h t))
    (prior : D B Γ (replayRow p q t removed)) :
    D B Γ (replayRow p q code removed) := by
  let hold := loopAccept p code removed
  have given : D B (hold :: Γ) hold := hyp
  have pieces := exactOpenScanCons p B α (hold :: Γ) code h t removed (wk cell) given
  exact impI (exact_OriginalScanConsIntro q code h t removed (wk cell)
    (replayInsert p q positive h removed (andL pieces)) (mp (wk prior) (andR pieces)))

private theorem replayLoop (p q : Program 3) (positive : OpenPositiveImplication p q)
    (code removed : OTerm α) (held : D B Γ (loopAccept p code removed)) :
    D B Γ (loopAccept q code removed) := by
  let theta := replayMotive p q removed
  have base : D B Γ (atCode theta z) := by
    rw [show atCode theta z = replayRow p q z removed from rowAtCode p q removed z]
    exact impI (exactOpenScanNil q B α _ removed)
  have step : D B Γ (constructors theta) := by
    apply actualFiniteUniversalIntroduction B α 3 Γ (constructorBody theta)
    let j : α → α ⊕ Fin 3 := Sum.inl
    let d : OTerm (α ⊕ Fin 3) := .var (.inr 0)
    let h : OTerm (α ⊕ Fin 3) := .var (.inr 1)
    let t : OTerm (α ⊕ Fin 3) := .var (.inr 2)
    let C := consGraph d h t
    let I := replayRow p q t (removed.relabel j)
    let Δ := I :: C :: Γ.map (fun f => f.relabel j)
    change D B (Γ.map (fun f => f.relabel j)) (C.imp ((atIndex theta 2).imp (atIndex theta 0)))
    simp only [theta,rowAtIndex]
    have cell : D B Δ C := ⟨Derivation.hypothesis (List.mem_cons_of_mem _ List.mem_cons_self)⟩
    have previous : D B Δ I := hyp
    exact impI (impI (replayCons p q positive d h t (removed.relabel j) cell previous))
  have ready := actualOriginalListInductionAtCode B α Γ theta code (andI base step)
  rw [show atCode theta code = replayRow p q code removed from rowAtCode p q removed code] at ready
  exact mp ready held

private theorem replayScan (p q : Program 3) (positive : OpenPositiveImplication p q)
    (added removed : OTerm α)
    (held : D B Γ (programGraph (scan p) (suc z) ![added,removed])) :
    D B Γ (programGraph (scan q) (suc z) ![added,removed]) := by
  apply optionGraphCases parser ![added] (programGraph (scan q) (suc z) ![added,removed])
  · intro γ j Δ keep missing
    rw [inputsRename] at missing
    simp only [programRename,binaryInputsRename,sucRelabel,zRelabel]
    let xs : Fin 2 → OTerm γ := ![added.relabel j,removed.relabel j]
    have old := renameInto held j Δ keep
    simp only [programRename,binaryInputsRename,sucRelabel,zRelabel] at old
    have o : D B Δ (programGraph parseRemoved z xs) := by
      apply compositionValue parser ![.projection 0] z xs ![added.relabel j] missing
      intro k
      obtain rfl := Fin.eq_zero k
      exact projectionValue 0 xs
    have rejected := zeroBranchElim parseRemoved (constantZero 2) (literal 2 1) (suc z) xs o
      (andL (conjunctionRecover poolReady (scanAt p) xs old))
    obtain ⟨bad⟩ := valueUnique (constantZero 2) (suc z) z xs rejected (constantZeroValue xs)
    exact ⟨Derivation.explosion (sucNeZeroApply bad)⟩
  · intro γ j Δ decoded keep parsed
    rw [inputsRename] at parsed
    simp only [programRename,binaryInputsRename,sucRelabel,zRelabel]
    have old := renameInto held j Δ keep
    simp only [programRename,binaryInputsRename,sucRelabel,zRelabel] at old
    have loop := exactOpenScanParser p B γ Δ (added.relabel j) (removed.relabel j) decoded parsed old
    exact exact_OriginalRawScanIntro q (added.relabel j) (removed.relabel j) decoded parsed
      (replayLoop p q positive decoded (removed.relabel j) loop)

theorem exact_OpenDirectReplay : OpenDirectReplay := by
  intro p q i count positive B α Γ s w t held
  apply exact_OpenDCore i p count B α Γ s w t (programGraph (dCore i q count) (suc z) ![s,w,t]) held
  intro β j Δ kept removed added _ _ e cut
  simp only [programRename,tripleInputsRename,sucRelabel,zRelabel]
  let S := s.relabel j
  let T := t.relabel j
  let next := tripleTerm 5 kept removed added
  rw [equalEqn] at e
  obtain ⟨eq⟩ := e
  have recomputed := exact_OriginalDCoreFromCut i q count S T kept removed added
    ⟨cut.scalarBoundary,cut.sourceObserver,cut.targetObserver,replayScan p q positive added removed cut.insertionScan⟩
  unfold programGraph at recomputed ⊢
  apply graphInputTransport B β 3 Δ _ (suc z) ![S,next,T] ![S,w.relabel j,T] _ recomputed
  intro k
  rw [onEquality]
  exact Fin.cases ⟨refl S⟩ (Fin.cases ⟨symm eq⟩ (Fin.cases ⟨refl T⟩ (fun j => Fin.elim0 j))) k

#print axioms exact_OpenDirectReplay

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsDirectReplayProofV1
