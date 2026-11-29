module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCursorSuffixTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenAboveSentenceProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalFiniteBlocksProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSourceIntroductionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionClosureSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphSyntaxProof

/-! Native binding and elimination of an admitted physical frame suffix.
Frozen target SHA-256 `0ec205532218f93eb66092c148ee5afb1e29a98a9ca21f3318097575b609a5f8`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCursorSuffixBindingProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionSyntaxProof (bindSubst exsSubst)
open ID1Completion.InternalSourceIntroductionSyntaxProof (formulaRelabelAsSubst termRelabelAsSubst)
open ID1Completion.InternalRecursionClosureSyntaxProof (conjunctionSubst liftedEmbedding)
open ID1Completion.InternalRecursionGraphSyntaxProof (witnessLift liftSubst)
open ID1Completion.InternalTagArithmeticSyntaxProof (emb eqnSubst sucSubst zSubst)
open ID1Completion.InternalFiniteBlocks (block)
open ID1Completion.InternalFiniteBlocksProof (actualFiniteExistentialIntroduction actualFiniteExistentialElimination)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralSingletonBoundOpenAboveSentenceProof (rawConsSubst)
open NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof (unarySubst)
open Paper16AccessibilityMilestoneStructuralStackFrameTargetsV1 (frameTerm)
open Paper16AccessibilityMilestoneStructuralStackCursorSuffixTargetsV1

private theorem rowSubst {α β : Type} (scalar : Program 1) (dst state src rest extra : OTerm α)
    (ts : α → OTerm β) :
    (cursorSuffixRow scalar dst state src rest extra).subst (fun a => emb (ts a)) =
      cursorSuffixRow scalar (dst.subst ts) (state.subst ts) (src.subst ts) (rest.subst ts) (extra.subst ts) := by
  simp only [cursorSuffixRow,conjunctionSubst,eqnSubst,unarySubst,frameTerm,rawConsSubst,sucSubst,zSubst]

private theorem blockSubst {α β : Type} {k : Nat} (phi : Formula (α ⊕ Fin k)) (ts : α → ID1Completion.InternalCalculus.Term β) :
    (block phi).subst ts = block (phi.subst (Sum.elim (fun a => (ts a).relabel Sum.inl)
        (fun i => .var (.inr i)))) := by
  unfold block
  rw [exsSubst,bindSubst]

theorem exact_CursorSuffixSubst {α β : Type} (scalar : Program 1) (dst state : OTerm α)
    (ts : α → OTerm β) :
    (cursorSuffix scalar dst state).subst (fun a => emb (ts a)) =
      cursorSuffix scalar (dst.subst ts) (state.subst ts) := by
  unfold cursorSuffix cursorSuffixMatrix
  rw [blockSubst,liftedEmbedding,rowSubst]
  simp only [liftSubst,Term.subst,Sum.elim_inr]

theorem exact_CursorSuffixRename {α β : Type} (scalar : Program 1) (dst state : OTerm α) (j : α → β) :
    (cursorSuffix scalar dst state).relabel j =
      cursorSuffix scalar (dst.relabel j) (state.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (cursorSuffix scalar dst state).subst (fun a => emb (.var (j a))) = _
  rw [exact_CursorSuffixSubst]
  simp only [← termRelabelAsSubst]

theorem exact_CursorSuffixIntro : CursorSuffixIntro := by
  intro scalar B α Γ dst state src rest extra same checked
  let vals : Fin 3 → OTerm α := ![src,rest,extra]
  apply actualFiniteExistentialIntroduction B α 3 Γ (cursorSuffixMatrix scalar dst state)
    (fun i => emb (vals i))
  have vector : Sum.elim FirstOrder.Language.Term.var (fun i => emb (vals i)) =
      (fun x => emb (Sum.elim FirstOrder.Language.Term.var vals x)) := by
    funext x
    cases x <;> rfl
  rw [vector]
  unfold cursorSuffixMatrix
  rw [rowSubst]
  simp only [witnessLift,Term.subst,Sum.elim_inr]
  obtain ⟨shell⟩ := same
  obtain ⟨held⟩ := checked
  exact ⟨Derivation.conjunctionIntroduction shell held⟩

theorem exact_CursorSuffixCases : CursorSuffixCases := by
  intro scalar B α Γ dst state goal packed next
  let row := cursorSuffixMatrix scalar dst state
  let j : α → α ⊕ Fin 3 := Sum.inl
  let Δ := row :: Γ.map (fun p => p.relabel j)
  let vars : Fin 3 → OTerm (α ⊕ Fin 3) := fun i => .var (.inr i)
  apply actualFiniteExistentialElimination B α 3 Γ row goal packed
  have keep (p : Formula α) (hp : p ∈ Γ) : p.relabel j ∈ Δ :=
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p,hp,rfl⟩)
  have scope : Derivation B Δ row := Derivation.hypothesis List.mem_cons_self
  exact next (α ⊕ Fin 3) j Δ (vars 0) (vars 1) (vars 2) keep
    ⟨Derivation.conjunctionLeft scope⟩ ⟨Derivation.conjunctionRight scope⟩

#print axioms exact_CursorSuffixIntro
#print axioms exact_CursorSuffixCases
#print axioms exact_CursorSuffixSubst
#print axioms exact_CursorSuffixRename

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCursorSuffixBindingProofV1
