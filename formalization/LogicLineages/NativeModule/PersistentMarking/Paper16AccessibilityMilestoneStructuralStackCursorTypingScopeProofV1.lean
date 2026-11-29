module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCursorTypingTargetsV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenAboveSentenceProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalFiniteBlocksProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsBindingProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalNumericIterationSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalQuotientComparisonProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionClosureSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSourceIntroductionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAdditionLawsProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

/-! Native arithmetic scope for the typed cursor, with fresh witnesses for the physical remainder.
Frozen target SHA-256 `4197fe1b2a11d593366f14ef41c224f713c03154b90f6d3158fbf7b62dc8dff5`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCursorTypingScopeProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalClosedPrograms (allBlock)
open ID1Completion.InternalClosedProgramsBindingProof (introduction elimination)
open ID1Completion.InternalFiniteBlocks (block)
open ID1Completion.InternalFiniteBlocksProof (actualFiniteExistentialIntroduction)
open ID1Completion.InternalGraphCompositionSyntaxProof (bindSubst exsSubst)
open ID1Completion.InternalNumericIterationSyntaxProof (repeatSubst)
open ID1Completion.InternalQuotientComparisonProof (orLeft orRight)
open ID1Completion.InternalRawListRecursionSyntaxProof (programSubst)
open ID1Completion.InternalRecursionClosureSyntaxProof (allBlockSubst conjunctionSubst liftedEmbedding)
open ID1Completion.InternalRecursionGraphSyntaxProof (witnessLift liftSubst)
open ID1Completion.InternalSourceIntroductionSyntaxProof (formulaRelabelAsSubst termRelabelAsSubst)
open ID1Completion.InternalAdditionLawsProof (impSubst liftNext varNext)
open ID1Completion.InternalTagArithmeticSyntaxProof (emb eqn eqnSubst z suc zSubst sucSubst
  bindEmbedding liftBind varBind nextEmbedding nextLift nextTerm)
open ID1Completion.InternalTagArithmeticSupportProof (natInduction)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralSingletonBoundOpenAboveSentenceProof (rawConsSubst tripleInputsSubst)
open NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof (unarySubst)
open Paper16AccessibilityMilestoneStructuralStackFrameTargetsV1 (frameTerm)
open Paper16AccessibilityMilestoneStructuralStackCursorTypingTargetsV2

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

abbrev D (B : Positive (Fin 1)) (Γ : List (Formula α)) (p : Formula α) :=
  Nonempty (Derivation B Γ p)

private theorem blockSubst {β : Type} {k : Nat} (phi : Formula (α ⊕ Fin k))
    (ts : α → ID1Completion.InternalCalculus.Term β) :
    (block phi).subst ts = block (phi.subst (Sum.elim (fun a => (ts a).relabel Sum.inl)
        (fun i => .var (.inr i)))) := by
  unfold block
  rw [exsSubst,bindSubst]

private theorem disjSubst {β : Type} (p q : Formula α) (ts : α → ID1Completion.InternalCalculus.Term β) :
    (p ⊔ q).subst ts = p.subst ts ⊔ q.subst ts := by
  change ((p.not).imp q).subst ts = ((p.subst ts).not).imp (q.subst ts)
  rw [impSubst]
  rfl

private theorem unaryInputsSubst {β : Type} (x : OTerm α) (ts : α → OTerm β) :
    (fun i : Fin 1 => ((![x] : Fin 1 → OTerm α) i).subst ts) = ![x.subst ts] := by
  funext i
  obtain rfl := Fin.eq_zero i
  rfl

private theorem outputNilSubst {β : Type} (dst ty state excess : OTerm α) (ts : α → OTerm β) :
    (cursorExhaustedRow dst ty state excess).subst (fun x => emb (ts x)) =
      cursorExhaustedRow (dst.subst ts) (ty.subst ts) (state.subst ts) (excess.subst ts) := by
  simp only [cursorExhaustedRow,conjunctionSubst,eqnSubst,rawConsSubst,zSubst,sucSubst,
    programSubst,tripleInputsSubst]

private theorem outputHitSubst {β : Type} (scalar : Program 1) (dst ty state arg rest srcTail : OTerm α)
    (ts : α → OTerm β) :
    (cursorMatchedRow scalar dst ty state arg rest srcTail).subst (fun x => emb (ts x)) =
      cursorMatchedRow scalar (dst.subst ts) (ty.subst ts) (state.subst ts)
        (arg.subst ts) (rest.subst ts) (srcTail.subst ts) := by
  simp only [cursorMatchedRow,conjunctionSubst,eqnSubst,programSubst,tripleInputsSubst,
    unaryInputsSubst,rawConsSubst,zSubst,sucSubst]

private theorem outputSubst {β : Type} (scalar : Program 1) (dst ty state : OTerm α) (ts : α → OTerm β) :
    (cursorTypingResult scalar dst ty state).subst (fun x => emb (ts x)) =
      cursorTypingResult scalar (dst.subst ts) (ty.subst ts) (state.subst ts) := by
  unfold cursorTypingResult cursorExhaustedBody cursorMatchedBody
  simp only [disjSubst,blockSubst,liftedEmbedding,outputNilSubst,outputHitSubst,liftSubst,
    Term.subst,Sum.elim_inr]

private theorem rowSubst {β : Type} (scalar : Program 1) (index src dst entries ty state : OTerm α)
    (ts : α → OTerm β) :
    (cursorTypingRow scalar index src dst entries ty state).subst (fun x => emb (ts x)) =
      cursorTypingRow scalar (index.subst ts) (src.subst ts) (dst.subst ts) (entries.subst ts)
        (ty.subst ts) (state.subst ts) := by
  simp only [cursorTypingRow,cursorTypingInputs,impSubst,conjunctionSubst,programSubst,
    unaryInputsSubst,tripleInputsSubst,frameTerm,rawConsSubst,zSubst,sucSubst,repeatSubst,outputSubst]

private theorem atSubst {β : Type} (scalar : Program 1) (index : OTerm α) (ts : α → OTerm β) :
    (cursorTypingAt scalar index).subst (fun x => emb (ts x)) = cursorTypingAt scalar (index.subst ts) := by
  unfold cursorTypingAt cursorTypingBody
  rw [allBlockSubst,liftedEmbedding,rowSubst]
  simp only [liftSubst,Term.subst,Sum.elim_inr]

theorem cursorTypingAtRename {β : Type} (scalar : Program 1) (index : OTerm α) (j : α → β) :
    (cursorTypingAt scalar index).relabel j = cursorTypingAt scalar (index.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (cursorTypingAt scalar index).subst (fun x => emb (.var (j x))) = _
  rw [atSubst]
  simp only [← termRelabelAsSubst]

theorem cursorTypingResultRename {β : Type} (scalar : Program 1) (dst ty state : OTerm α) (j : α → β) :
    (cursorTypingResult scalar dst ty state).relabel j =
      cursorTypingResult scalar (dst.relabel j) (ty.relabel j) (state.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (cursorTypingResult scalar dst ty state).subst (fun x => emb (.var (j x))) = _
  rw [outputSubst]
  simp only [← termRelabelAsSubst]

private theorem witnessEmb {k : Nat} (tape : Fin k → OTerm α) :
    Sum.elim FirstOrder.Language.Term.var (fun i => emb (tape i)) =
      (fun x => emb (Sum.elim FirstOrder.Language.Term.var tape x)) := by
  funext x
  cases x <;> rfl

theorem exact_CursorTypingExhausted (scalar : Program 1) (dst ty state excess : OTerm α)
    (held : D B Γ (cursorExhaustedRow dst ty state excess)) : D B Γ (cursorTypingResult scalar dst ty state) := by
  let vals : Fin 1 → OTerm α := fun _ => excess
  apply Nonempty.map orLeft
  apply actualFiniteExistentialIntroduction B α 1 Γ (cursorExhaustedBody dst ty state) (fun i => emb (vals i))
  rw [witnessEmb]
  simp only [cursorExhaustedBody,outputNilSubst,witnessLift,Term.subst,Sum.elim_inr]
  exact held

theorem exact_CursorTypingMatched (scalar : Program 1) (dst ty state arg rest srcTail : OTerm α)
    (held : D B Γ (cursorMatchedRow scalar dst ty state arg rest srcTail)) :
    D B Γ (cursorTypingResult scalar dst ty state) := by
  let vals : Fin 3 → OTerm α := ![arg,rest,srcTail]
  apply Nonempty.map orRight
  apply actualFiniteExistentialIntroduction B α 3 Γ (cursorMatchedBody scalar dst ty state) (fun i => emb (vals i))
  rw [witnessEmb]
  simp only [cursorMatchedBody,outputHitSubst,witnessLift,Term.subst,Sum.elim_inr]
  exact held

theorem exact_CursorTypingAt (scalar : Program 1) (index src dst entries ty state : OTerm α)
    (held : D B Γ (cursorTypingAt scalar index)) :
    D B Γ (cursorTypingRow scalar index src dst entries ty state) := by
  let vals : Fin 5 → OTerm α := ![src,dst,entries,ty,state]
  obtain ⟨p⟩ := elimination B α 5 Γ (cursorTypingBody scalar index) (fun i => emb (vals i)) held
  rw [witnessEmb] at p
  simp only [cursorTypingBody,rowSubst,witnessLift,Term.subst,Sum.elim_inr] at p
  exact ⟨p⟩

theorem exact_CursorTypingIntro (scalar : Program 1) (index : OTerm α)
    (row : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (src dst entries ty state : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) → D B Δ (cursorTypingRow scalar (index.relabel j) src dst entries ty state)) :
    D B Γ (cursorTypingAt scalar index) := by
  let vars : Fin 5 → OTerm (α ⊕ Fin 5) := fun i => .var (.inr i)
  apply introduction B α 5 Γ (cursorTypingBody scalar index)
  exact row (α ⊕ Fin 5) Sum.inl _ (vars 0) (vars 1) (vars 2) (vars 3) (vars 4)
    (fun f h => List.mem_map.mpr ⟨f,h,rfl⟩)

theorem exact_CursorTypingInduction (scalar : Program 1) (index : OTerm α)
    (base : D B Γ (cursorTypingAt scalar z))
    (step : ∀ (β : Type) (Δ : List (Formula β)) (n : OTerm β),
      D B Δ (cursorTypingAt scalar n) → D B Δ (cursorTypingAt scalar (suc n))) :
    D B Γ (cursorTypingAt scalar index) := by
  let n : OTerm (α ⊕ Fin 1) := .var (.inr 0)
  let motive := cursorTypingAt scalar n
  have start : D B Γ (instantiate motive (emb z)) := by
    simpa only [motive,n,instantiate,bindEmbedding,atSubst,varBind] using base
  have succ : D B (motive :: Γ.map weaken) (successorInstance motive) := by
    have next := step (α ⊕ Fin 1) (motive :: Γ.map weaken) n ⟨.hypothesis List.mem_cons_self⟩
    simpa only [motive,n,successorInstance,nextEmbedding,atSubst,nextLift,nextTerm,Term.subst,Sum.elim_inr]
      using next
  obtain ⟨s⟩ := start
  obtain ⟨t⟩ := succ
  have all := Derivation.universalElimination (emb index) (natInduction motive s t)
  simpa only [motive,n,instantiate,bindEmbedding,atSubst,varBind] using (Nonempty.intro all)

#print axioms exact_CursorTypingExhausted
#print axioms exact_CursorTypingMatched
#print axioms exact_CursorTypingAt
#print axioms exact_CursorTypingIntro
#print axioms exact_CursorTypingInduction

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCursorTypingScopeProofV1
