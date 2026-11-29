module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsRawAppendTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchControlChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFunctionalRawRepackProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawTickShapeEmitterProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestPredecessorProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsRawAppendProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchElim)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover programCases programCompositionCases)
open ID1Completion.InternalApplicationValidityStackAppend (append)
open ID1Completion.InternalControlGraphSupportProof (compositionValue programRename valueUnique headTransport)
open ID1Completion.InternalEqualityTestPredecessorProof (predecessorSuccessor)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalListCodec (consCode)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSupportProof (sucNeZeroApply)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalFreshProbeDispatchControlChecks (exact_DispatchControlAST)
open NumberedWindowInternalFreshProbeDispatchProgram (literal predOne afterPredecessor)
open NumberedWindowInternalFreshProbeProof (optionGraphCases)
open NumberedWindowInternalFunctionalRawRepack (repack)
open NumberedWindowInternalFunctionalRawRepackProof (exact_FunctionalRawRepackParser)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalScratchAppendOpenTargets (appendGraph)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalSparseRawTickShapeEmitterProof (consOfGraph)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsLiteralTargetsV1
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsRawAppendTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem freshValue (xs : Fin 3 → OTerm α) (dom : OTerm α)
    (reported : D B Γ (programGraph fAbsDomain dom xs)) :
    D B Γ (programGraph fAbsFresh (namedTerm 1 dom z) xs) := by
  unfold fAbsFresh namedTerm
  refine consOfGraph _ _ _ _ xs (literalGraph 1 xs) ?_
  refine consOfGraph _ _ _ _ xs reported ?_
  exact consOfGraph _ _ _ _ xs (constantZeroValue xs) (constantZeroValue xs)

private theorem afterParse (xs : Fin 3 → OTerm α) (old : OTerm α)
    (view : D B Γ (programGraph fAbsParsedExtras (suc old) xs)) :
    D B Γ (programGraph (afterPredecessor fAbsParsedExtras) old xs) := by
  have pred : D B Γ (programGraph predOne old ![suc old]) := by
    rw [exact_DispatchControlAST.2.2.1]
    exact predecessorSuccessor old
  apply compositionValue predOne (Fin.cons fAbsParsedExtras Fin.elim0) old xs ![suc old] pred
  intro i
  obtain rfl := Fin.eq_zero i
  exact view

private theorem fromParse (q w r dom shifted extra old : OTerm α) (goal : Formula α)
    (binderType : D B Γ (programGraph fAbsDomain dom ![q,w,r]))
    (shiftedReport : D B Γ (programGraph fAbsShiftedExtras shifted ![q,w,r]))
    (accepted : D B Γ (programGraph fAbsExtras extra ![q,w,r]))
    (parsed : D B Γ (programGraph fAbsParsedExtras (suc old) ![q,w,r]))
    (use : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (singleton joined : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (parserGraph (suc (old.relabel j)) (shifted.relabel j)) →
      D B Δ (consGraph singleton (namedTerm 1 (dom.relabel j) z) z) →
      D B Δ (appendGraph joined (old.relabel j) singleton) →
      D B Δ (parserGraph (suc joined) (extra.relabel j)) → D B Δ (goal.relabel j)) : D B Γ goal := by
  let xs : Fin 3 → OTerm α := ![q,w,r]
  let left := afterPredecessor fAbsParsedExtras
  let right : Program 3 := .composition consCode ![fAbsFresh,constantZero 3]
  let ps : Fin 2 → Program 3 := ![left,right]
  apply programCases fAbsAppendedScratch xs goal
  intro β j Δ joined keep appendRun
  simp only [xs,tripleInputsRename] at appendRun
  apply programCompositionCases append ps joined ![q.relabel j,w.relabel j,r.relabel j]
    (goal.relabel j) appendRun
  intro γ k ys Θ stay app components
  let m := k ∘ j
  let q' := q.relabel m
  let w' := w.relabel m
  let r' := r.relabel m
  let tape : Fin 3 → OTerm γ := ![q',w',r']
  let actual := joined.relabel k
  let singleton := ys 1
  have joinedScope (f : Formula α) (hf : f ∈ Γ) : f.relabel m ∈ Θ := by
    simpa only [m,formulaRelabelComposition] using stay _ (keep f hf)
  have whole := renameInto appendRun k Θ stay
  simp only [programRename,tripleInputsRename,Term.relabel_relabel] at whole
  have piece (i : Fin 2) : D B Θ (programGraph (ps i) (ys i) tape) := by
    simpa only [tape,q',w',r',m,tripleInputsRename,Term.relabel_relabel] using components i
  have tag := renameInto binderType m Θ joinedScope
  rw [programRename,tripleInputsRename] at tag
  have fresh := freshValue tape (dom.relabel m) tag
  have properSingleton : D B Θ (consGraph singleton (namedTerm 1 (dom.relabel m) z) z) := by
    apply compositionRecover consCode ![fAbsFresh,constantZero 3] singleton tape
      ![namedTerm 1 (dom.relabel m) z,z] (piece 1)
    intro i
    exact Fin.cases fresh (Fin.cases (constantZeroValue tape) (fun e => Fin.elim0 e)) i
  have rawParsed := renameInto parsed m Θ joinedScope
  simp only [programRename,tripleInputsRename,sucRelabel] at rawParsed
  have correct := afterParse tape (old.relabel m) rawParsed
  have same := valueUnique left (ys 0) (old.relabel m) tape (piece 0) correct
  have tuple : (Fin.cons (ys 0) (![singleton] : Fin 1 → OTerm γ)) = ys := by
    funext i
    exact Fin.cases rfl (Fin.cases rfl (fun e => Fin.elim0 e)) i
  have atApp : D B Θ (appendGraph actual (old.relabel m) singleton) := by
    apply headTransport append actual (ys 0) (old.relabel m) ![singleton] same
    simpa only [tuple] using app
  have lifted := renameInto shiftedReport m Θ joinedScope
  rw [programRename,tripleInputsRename] at lifted
  have parseShift : D B Θ (parserGraph (suc (old.relabel m)) (shifted.relabel m)) := by
    apply compositionRecover parser ![fAbsShiftedExtras] (suc (old.relabel m)) tape ![shifted.relabel m] rawParsed
    intro i
    obtain rfl := Fin.eq_zero i
    exact lifted
  have output := renameInto accepted m Θ joinedScope
  rw [programRename,tripleInputsRename] at output
  have replay : D B Θ (programGraph repack (extra.relabel m) ![actual]) := by
    apply compositionRecover repack ![fAbsAppendedScratch] (extra.relabel m) tape ![actual] output
    intro i
    obtain rfl := Fin.eq_zero i
    exact whole
  rw [formulaRelabelComposition]
  exact use γ m Θ singleton actual joinedScope parseShift properSingleton atApp
    (exact_FunctionalRawRepackParser (extra.relabel m) actual replay)

theorem exact_FAbsRawAppend : FAbsRawAppend := by
  intro B α Γ q w r dom shifted extra goal binderType shiftedReport extraReport guarded use
  let xs : Fin 3 → OTerm α := ![q,w,r]
  apply optionGraphCases fAbsParsedExtras xs goal
  · intro β j Δ keep missing
    let tape : Fin 3 → OTerm β := ![q.relabel j,w.relabel j,r.relabel j]
    simp only [xs,tripleInputsRename] at missing
    have active := renameInto guarded j Δ keep
    simp only [bit,programRename,tripleInputsRename,sucRelabel,zRelabel] at active
    have empty := zeroBranchElim fAbsParsedExtras (constantZero 3) (literal 3 1) (suc z) tape missing active
    obtain ⟨eq⟩ := valueUnique (constantZero 3) (suc z) z tape empty (constantZeroValue tape)
    exact ⟨Derivation.explosion (sucNeZeroApply eq)⟩
  · intro β j Δ old keep present
    simp only [xs,tripleInputsRename] at present
    have dom' := renameInto binderType j Δ keep
    have shift' := renameInto shiftedReport j Δ keep
    have extra' := renameInto extraReport j Δ keep
    simp only [programRename,tripleInputsRename] at dom' shift' extra'
    apply fromParse (q.relabel j) (w.relabel j) (r.relabel j) (dom.relabel j) (shifted.relabel j)
      (extra.relabel j) old (goal.relabel j) dom' shift' extra' present
    intro γ k Θ singleton joined stay oldRead binderSplice appendRead output
    let m := k ∘ j
    have scope (φ : Formula α) (hf : φ ∈ Γ) : φ.relabel m ∈ Θ := by
      simpa only [m,formulaRelabelComposition] using stay _ (keep φ hf)
    rw [formulaRelabelComposition]
    exact use γ m Θ (old.relabel k) singleton joined scope
      (by simpa only [m,Term.relabel_relabel] using oldRead)
      (by simpa only [m,Term.relabel_relabel] using binderSplice)
      appendRead
      (by simpa only [m,Term.relabel_relabel] using output)

#print axioms exact_FAbsRawAppend

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsRawAppendProofV1
