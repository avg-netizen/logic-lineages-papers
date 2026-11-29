module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleMatrixFocusTargetsV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionClosureSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSourceIntroductionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalFiniteBlocksSubstitutionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalQuotientComparisonSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsBindingProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenAboveSentenceProof

/-! Frozen targetfcef5621fdaccffabfb782034adcd1a04c59b4c2568fc38b3a390d9c099e3758.
The head and both actual outputs are quantified inside the object count row. -/
@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleMatrixFocusSyntaxProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalClosedPrograms (allBlock)
open ID1Completion.InternalClosedProgramsBindingProof
open ID1Completion.InternalTagArithmeticSyntaxProof
  (emb bindTerm bindEmbedding nextEmbedding nextTerm suc sucSubst zSubst)
open ID1Completion.InternalRecursionGraphSyntaxProof (witnessLift liftSubst)
open ID1Completion.InternalRecursionClosureSyntaxProof (allBlockSubst liftedEmbedding conjunctionSubst)
open ID1Completion.InternalRawListRecursionSyntaxProof (programSubst)
open ID1Completion.InternalSourceIntroductionSyntaxProof (formulaRelabelAsSubst termRelabelAsSubst)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalQuotientComparisonSyntaxProof (orderSubst)
open ID1Completion.InternalAdditionLawsProof (impSubst)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalLiteralSingletonBoundOpenAboveSentenceProof (rawConsSubst)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusTargetsV1 (contextFocus)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1 (singletonMatrixValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEmptyArgsTargetsV1 (matrixArgumentValue)
attribute [local irreducible] programGraph

private theorem inputs3Subst {α β : Type} (a b c : OTerm α) (ts : α → OTerm β) :
    (fun i : Fin 3 => ((![a,b,c] : Fin 3 → OTerm α) i).subst ts) = ![a.subst ts,b.subst ts,c.subst ts] := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun q => Fin.elim0 q))) i

def focusClause {α : Type} (bound : Program 3)
    (position input depth left right a b ml mr ma mb : OTerm α) : Formula α :=
  (programGraph contextFocus (rawCons a b) ![position,left,right] ⊓
    (programGraph (matrixArgumentValue bound) ml ![input,depth,left] ⊓
      (programGraph (matrixArgumentValue bound) mr ![input,depth,right] ⊓
        (programGraph (singletonMatrixValue bound) (suc ma) ![input,depth,a] ⊓
          programGraph (singletonMatrixValue bound) (suc mb) ![input,depth,b])))).imp
    (programGraph contextFocus (rawCons ma mb) ![position,ml,mr])
def focusAtValues {α : Type} (bound : Program 3) (position : OTerm α) (v : Fin 10 → OTerm α) : Formula α :=
  focusClause bound position (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9)
def focusMatrix {α : Type} (bound : Program 3) (position : OTerm α) : Formula (α ⊕ Fin 10) :=
  focusAtValues bound (position.relabel Sum.inl) (fun i => .var (.inr i))
def focusRow {α : Type} (bound : Program 3) (position : OTerm α) : Formula α := allBlock (focusMatrix bound position)

theorem focusClauseSubst {α β : Type} (bound : Program 3)
    (position input depth left right a b ml mr ma mb : OTerm α) (ts : α → OTerm β) :
    (focusClause bound position input depth left right a b ml mr ma mb).subst (fun x => emb (ts x)) =
      focusClause bound (position.subst ts) (input.subst ts) (depth.subst ts)
        (left.subst ts) (right.subst ts) (a.subst ts) (b.subst ts)
        (ml.subst ts) (mr.subst ts) (ma.subst ts) (mb.subst ts) := by
  simp only [focusClause,impSubst,conjunctionSubst,programSubst,inputs3Subst,rawConsSubst,sucSubst]
theorem focusAtValuesSubst {α β : Type} (bound : Program 3) (position : OTerm α)
    (v : Fin 10 → OTerm α) (ts : α → OTerm β) :
    (focusAtValues bound position v).subst (fun x => emb (ts x)) =
      focusAtValues bound (position.subst ts) (fun i => (v i).subst ts) := by
  exact focusClauseSubst bound position (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) ts

theorem focusRowSubst {α β : Type} (bound : Program 3) (position : OTerm α) (ts : α → OTerm β) :
    (focusRow bound position).subst (fun x => emb (ts x)) = focusRow bound (position.subst ts) := by
  unfold focusRow focusMatrix
  rw [allBlockSubst,liftedEmbedding]
  simp only [focusAtValuesSubst,liftSubst,FirstOrder.Language.Term.subst,Sum.elim_inr]
theorem focusRowRename {α β : Type} (bound : Program 3) (position : OTerm α) (j : α → β) :
    (focusRow bound position).relabel j = focusRow bound (position.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (focusRow bound position).subst (fun x => emb (.var (j x))) = _
  rw [focusRowSubst]
  simp only [← termRelabelAsSubst]
theorem focusMatrixWitness {α : Type} (bound : Program 3) (position : OTerm α) (v : Fin 10 → OTerm α) :
    (focusMatrix bound position).subst (Sum.elim FirstOrder.Language.Term.var (fun i => emb (v i))) =
      focusAtValues bound position v := by
  have he : Sum.elim FirstOrder.Language.Term.var (fun i => emb (v i)) =
      (fun a => emb (Sum.elim FirstOrder.Language.Term.var v a)) := by
    funext a
    cases a <;> rfl
  unfold focusMatrix
  rw [he,focusAtValuesSubst]
  simp only [witnessLift,FirstOrder.Language.Term.subst,Sum.elim_inr]
theorem focusRowInstantiate {α : Type} (bound : Program 3) (position : OTerm (α ⊕ Fin 1)) (t : OTerm α) :
    instantiate (focusRow bound position) (emb t) = focusRow bound (position.subst (bindTerm t)) := by
  rw [instantiate,bindEmbedding,focusRowSubst]
theorem focusRowSuccessor {α : Type} (bound : Program 3) (position : OTerm (α ⊕ Fin 1)) :
    successorInstance (focusRow bound position) = focusRow bound (position.subst nextTerm) := by
  rw [successorInstance,nextEmbedding,focusRowSubst]

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
theorem focusRowUse (bound : Program 3) (position : OTerm α) (v : Fin 10 → OTerm α)
    (held : D B Γ (focusRow bound position)) : D B Γ (focusAtValues bound position v) := by
  have got := actualFiniteUniversalElimination B α 10 Γ (focusMatrix bound position) (fun i => emb (v i)) held
  rw [focusMatrixWitness] at got
  exact got
theorem focusRowIntro (bound : Program 3) (position : OTerm α)
    (step : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (v : Fin 10 → OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) → D B Δ (focusAtValues bound (position.relabel j) v)) :
    D B Γ (focusRow bound position) := by
  unfold focusRow
  apply actualFiniteUniversalIntroduction B α 10 Γ
  let j : α → α ⊕ Fin 10 := Sum.inl
  let Δ := Γ.map (fun f => f.relabel j)
  exact step (α ⊕ Fin 10) j Δ (fun i => .var (.inr i))
    (fun f mem => List.mem_map.mpr ⟨f,mem,rfl⟩)
#print axioms focusRowUse
#print axioms focusRowIntro
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleMatrixFocusSyntaxProofV1
