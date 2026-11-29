module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextFocusCutTargetsV2
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsBindingProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalFiniteBlocksProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSourceIntroductionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.SourceComputabilityCompletion.OriginalContextInsertionSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenAboveSentenceProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextFocusCutSyntaxProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAdditionLawsProof (impSubst)
open ID1Completion.InternalClosedPrograms (allBlock)
open ID1Completion.InternalClosedProgramsBindingProof (actualFiniteUniversalIntroduction actualFiniteUniversalElimination)
open ID1Completion.InternalFiniteBlocks (block)
open ID1Completion.InternalFiniteBlocksProof (actualFiniteExistentialIntroduction actualFiniteExistentialElimination)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open ID1Completion.InternalRawListRecursionSyntaxProof (programSubst consTermSubst emptySubst)
open ID1Completion.InternalRecursionClosureSyntaxProof (allBlockSubst conjunctionSubst liftedEmbedding)
open ID1Completion.InternalRecursionGraphSyntaxProof (liftSubst witnessLift)
open ID1Completion.InternalSourceIntroductionSyntaxProof (formulaRelabelAsSubst termRelabelAsSubst)
open ID1Completion.InternalTagArithmeticSyntaxProof
  (emb bindTerm bindEmbedding nextEmbedding nextTerm sucSubst zSubst)
open ID1Completion.SourceComputabilityCompletion.OriginalContextInsertionSyntaxProof (blockSubst)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralSingletonBoundOpenAboveSentenceProof (rawConsSubst)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneWrappedJoinedContextFocusCutTargetsV2

attribute [local irreducible] programGraph

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem unarySubst {β : Type} (u : OTerm α) (ts : α → OTerm β) :
    (fun i : Fin 1 => ((![u] : Fin 1 → OTerm α) i).subst ts) = ![u.subst ts] := by
  funext i
  exact Fin.cases rfl (fun j => Fin.elim0 j) i

private theorem binarySubst {β : Type} (u v : OTerm α) (ts : α → OTerm β) :
    (fun i : Fin 2 => ((![u,v] : Fin 2 → OTerm α) i).subst ts) = ![u.subst ts,v.subst ts] := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)) i

private theorem ternarySubst {β : Type} (u v w : OTerm α) (ts : α → OTerm β) :
    (fun i : Fin 3 => ((![u,v,w] : Fin 3 → OTerm α) i).subst ts) =
      ![u.subst ts,v.subst ts,w.subst ts] := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j))) i

private theorem dataSubst {β : Type} (a b l r rest lcut rcut : OTerm α) (ts : α → OTerm β) :
    (FocusCutData a b l r rest lcut rcut).subst (fun x => emb (ts x)) =
      FocusCutData (a.subst ts) (b.subst ts) (l.subst ts) (r.subst ts) (rest.subst ts)
        (lcut.subst ts) (rcut.subst ts) := by
  simp only [FocusCutData,consGraph,programSubst,conjunctionSubst,consTermSubst,emptySubst,
    binarySubst,sucSubst,zSubst]

private theorem cutSubst {β : Type} (a b l r : OTerm α) (ts : α → OTerm β) :
    (FocusScratchCut a b l r).subst (fun x => emb (ts x)) =
      FocusScratchCut (a.subst ts) (b.subst ts) (l.subst ts) (r.subst ts) := by
  unfold FocusScratchCut FocusCutMatrix
  rw [blockSubst,liftedEmbedding]
  simp only [dataSubst,liftSubst,Term.subst,Sum.elim_inr]

theorem focusScratchCutRename {β : Type} (a b l r : OTerm α) (j : α → β) :
    (FocusScratchCut a b l r).relabel j = FocusScratchCut (a.relabel j) (b.relabel j) (l.relabel j) (r.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (FocusScratchCut a b l r).subst (fun x => emb (.var (j x))) = _
  simp only [cutSubst,← termRelabelAsSubst]

private theorem premiseSubst {β : Type} (i a b l r ls rs : OTerm α) (ts : α → OTerm β) :
    (FocusCutPremises i l r a b ls rs).subst (fun x => emb (ts x)) =
      FocusCutPremises (i.subst ts) (l.subst ts) (r.subst ts) (a.subst ts) (b.subst ts)
        (ls.subst ts) (rs.subst ts) := by
  simp only [FocusCutPremises,unary,programSubst,conjunctionSubst,unarySubst,ternarySubst,rawConsSubst,sucSubst]

private theorem clauseSubst {β : Type} (i : OTerm α) (v : Fin 6 → OTerm α) (ts : α → OTerm β) :
    (FocusCutClause i v).subst (fun x => emb (ts x)) =
      FocusCutClause (i.subst ts) (fun k => (v k).subst ts) := by
  simp only [FocusCutClause,impSubst,premiseSubst,cutSubst]

private theorem rowSubst {β : Type} (i : OTerm α) (ts : α → OTerm β) :
    (FocusCutRow i).subst (fun x => emb (ts x)) = FocusCutRow (i.subst ts) := by
  unfold FocusCutRow FocusCutRowMatrix
  rw [allBlockSubst,liftedEmbedding]
  simp only [clauseSubst,liftSubst,Term.subst,Sum.elim_inr]

theorem focusCutRowRename {β : Type} (i : OTerm α) (j : α → β) :
    (FocusCutRow i).relabel j = FocusCutRow (i.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (FocusCutRow i).subst (fun x => emb (.var (j x))) = _
  simp only [rowSubst,← termRelabelAsSubst]

theorem focusCutRowInstantiate (i : OTerm (α ⊕ Fin 1)) (t : OTerm α) :
    instantiate (FocusCutRow i) (emb t) = FocusCutRow (i.subst (bindTerm t)) := by
  rw [instantiate,bindEmbedding,rowSubst]

theorem focusCutRowSuccessor (i : OTerm (α ⊕ Fin 1)) :
    successorInstance (FocusCutRow i) = FocusCutRow (i.subst nextTerm) := by
  rw [successorInstance,nextEmbedding,rowSubst]

private theorem witnessTape {k : Nat} (v : Fin k → OTerm α) :
    Sum.elim FirstOrder.Language.Term.var (fun i => emb (v i)) =
      (fun x => emb (Sum.elim FirstOrder.Language.Term.var v x)) := by
  funext x
  cases x <;> rfl

theorem focusCutIntro (a b l r rest lcut rcut : OTerm α)
    (held : D B Γ (FocusCutData a b l r rest lcut rcut)) : D B Γ (FocusScratchCut a b l r) := by
  let v : Fin 3 → OTerm α := ![rest,lcut,rcut]
  unfold FocusScratchCut
  apply actualFiniteExistentialIntroduction B α 3 Γ (FocusCutMatrix a b l r) (fun i => emb (v i))
  rw [witnessTape]
  simpa only [FocusCutMatrix,dataSubst,witnessLift,Term.subst,Sum.elim_inr,
    show v 0 = rest from rfl,show v 1 = lcut from rfl,show v 2 = rcut from rfl] using held

theorem focusCutCases (a b l r : OTerm α) (goal : Formula α)
    (held : D B Γ (FocusScratchCut a b l r))
    (use : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (rest lcut rcut : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (FocusCutData (a.relabel j) (b.relabel j) (l.relabel j) (r.relabel j) rest lcut rcut) →
      D B Δ (goal.relabel j)) : D B Γ goal := by
  apply actualFiniteExistentialElimination B α 3 Γ (FocusCutMatrix a b l r) goal held
  let j : α → α ⊕ Fin 3 := Sum.inl
  let Δ := FocusCutMatrix a b l r :: Γ.map (fun f => f.relabel j)
  exact use (α ⊕ Fin 3) j Δ (.var (.inr 0)) (.var (.inr 1)) (.var (.inr 2))
    (fun f hf => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f,hf,rfl⟩)) ⟨Derivation.hypothesis List.mem_cons_self⟩

theorem focusCutRowUse (i : OTerm α) (v : Fin 6 → OTerm α)
    (held : D B Γ (FocusCutRow i)) : D B Γ (FocusCutClause i v) := by
  have result := actualFiniteUniversalElimination B α 6 Γ (FocusCutRowMatrix i) (fun k => emb (v k)) held
  rw [witnessTape,FocusCutRowMatrix,clauseSubst] at result
  simpa only [witnessLift,Term.subst,Sum.elim_inr] using result

theorem focusCutRowIntro (i : OTerm α)
    (use : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (v : Fin 6 → OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) → D B Δ (FocusCutClause (i.relabel j) v)) :
    D B Γ (FocusCutRow i) := by
  unfold FocusCutRow
  apply actualFiniteUniversalIntroduction B α 6 Γ
  let j : α → α ⊕ Fin 6 := Sum.inl
  let Δ := Γ.map (fun f => f.relabel j)
  exact use (α ⊕ Fin 6) j Δ (fun k => .var (.inr k))
    (fun f hf => List.mem_map.mpr ⟨f,hf,rfl⟩)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextFocusCutSyntaxProofV1

#print axioms LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextFocusCutSyntaxProofV1.focusCutIntro
#print axioms LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextFocusCutSyntaxProofV1.focusCutCases
#print axioms LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextFocusCutSyntaxProofV1.focusCutRowUse
#print axioms LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextFocusCutSyntaxProofV1.focusCutRowIntro
