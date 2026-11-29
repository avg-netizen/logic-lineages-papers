module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorSlotClassTargetsV2
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalFiniteBlocksSubstitutionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionClosureSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAccessibilityRulesSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSourceIntroductionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawTickShapeSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNumberedLayerOpenDataProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedGrammarOrdinaryOwnTermPartProof

/-! Exact binder laws for frozen constructor class target920b2c0c76b758756a384abc9bed2da2a557555f789d992b60bdefd8fb0ad1d9. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorSlotClassSyntaxProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalFiniteBlocksSubstitutionProof (existsSubst)
open ID1Completion.InternalRecursionClosureSyntaxProof (conjunctionSubst liftedEmbedding)
open ID1Completion.InternalRecursionGraphSyntaxProof (liftSubst)
open ID1Completion.InternalRawListRecursionSyntaxProof (programSubst)
open ID1Completion.InternalSourceIntroductionSyntaxProof (formulaRelabelAsSubst termRelabelAsSubst)
open ID1Completion.InternalAccessibilityRulesSyntaxProof (numeralSubst)
open ID1Completion.InternalTagArithmeticSyntaxProof (emb bindEmbedding liftBind varBind sucSubst zSubst eqn)
open ID1Completion.InternalTagArithmeticSupportProof (congTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open NumberedWindowInternalSparseRawTickShapeSyntaxProof (rawConsSubst)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparseScalarEdge (windowTape)
open NumberedWindowInternalCoverSelectedGrammarOrdinaryOwnTargets (ordinaryKey)
open NumberedWindowInternalCoverOrdinaryLayerTargets (taggedTerm)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalCoverNumberedLayerTargets (numberedTerm)
open NumberedWindowInternalCoverNumberedLayerOpenDataProof (numberedRename)
open NumberedWindowInternalCoverSelectedGrammarOrdinaryOwnTermPartProof (ordinaryRename)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneCommonTupleConstructorSlotTargetsV1 (slotParent)
open Paper16AccessibilityMilestoneCommonTupleSparseListContextTargetsV2 (sparsePrepend)
open Paper16AccessibilityMilestoneCommonTupleClassMotiveTargetsV1 (motiveAt motiveRename)
open Paper16AccessibilityMilestoneCommonTupleConstructorSlotClassTargetsV2

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

theorem slotParentSubst {β : Type} (numbered extras : Bool) (h t k fixed args : OTerm α) (ts : α → OTerm β) :
    (slotParent numbered extras h t k fixed args).subst ts =
      slotParent numbered extras (h.subst ts) (t.subst ts) (k.subst ts) (fixed.subst ts) (args.subst ts) := by
  cases numbered <;> cases extras <;>
    simp only [slotParent,Bool.false_eq_true,if_false,if_true,ordinaryKey,taggedTerm,namedTerm,
      numberedTerm,rawConsSubst,numeralSubst,zSubst]

theorem slotParentRename {β : Type} (numbered extras : Bool) (h t k fixed args : OTerm α) (j : α → β) :
    (slotParent numbered extras h t k fixed args).relabel j =
      slotParent numbered extras (h.relabel j) (t.relabel j) (k.relabel j) (fixed.relabel j) (args.relabel j) := by
  cases numbered <;> cases extras <;> simp only [slotParent,Bool.false_eq_true,if_false,if_true,ordinaryRename,numberedRename]

theorem slotParentEqual (numbered extras : Bool) (h t k fixed args args' : OTerm α)
    (same : D B Γ (eqn args args')) :
    D B Γ (eqn (slotParent numbered extras h t k fixed args) (slotParent numbered extras h t k fixed args')) := by
  let template : OTerm (α ⊕ Fin 1) := slotParent numbered extras (h.relabel Sum.inl) (t.relabel Sum.inl)
    (k.relabel Sum.inl) (fixed.relabel Sum.inl) (.var (.inr 0))
  have moved := congTerm template (Classical.choice same)
  simpa only [template,slotParentSubst,liftBind,varBind] using Nonempty.intro moved

private theorem twoSubst {β : Type} (x y : OTerm α) (ts : α → OTerm β) :
    (fun i : Fin 2 => ((![x,y] : Fin 2 → OTerm α) i).subst ts) = ![x.subst ts,y.subst ts] := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i)) i
private theorem threeSubst {β : Type} (x y z : OTerm α) (ts : α → OTerm β) :
    (fun i : Fin 3 => ((![x,y,z] : Fin 3 → OTerm α) i).subst ts) = ![x.subst ts,y.subst ts,z.subst ts] := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))) i

theorem slotObservedSubst {β : Type} (Q L : LogicLineages.ComputabilityKnowledge.GorbowPRProgram.Program 3)
    (numbered extras : Bool) (ctx parentTy h t k fixed front tail child value : OTerm α) (ts : α → OTerm β) :
    (slotObserved Q L numbered extras ctx parentTy h t k fixed front tail child value).subst (fun a => emb (ts a)) =
      slotObserved Q L numbered extras (ctx.subst ts) (parentTy.subst ts) (h.subst ts) (t.subst ts)
        (k.subst ts) (fixed.subst ts) (front.subst ts) (tail.subst ts) (child.subst ts) (value.subst ts) := by
  unfold slotObserved slotObservationRow
  rw [existsSubst,liftedEmbedding]
  simp only [conjunctionSubst,windowAt,windowTape,programSubst,twoSubst,threeSubst,
    slotParentSubst,rawConsSubst,sucSubst,zSubst,liftSubst,FirstOrder.Language.Term.subst,Sum.elim_inr]

theorem slotObservedRename {β : Type} (Q L : LogicLineages.ComputabilityKnowledge.GorbowPRProgram.Program 3)
    (numbered extras : Bool) (ctx parentTy h t k fixed front tail child value : OTerm α) (j : α → β) :
    (slotObserved Q L numbered extras ctx parentTy h t k fixed front tail child value).relabel j =
      slotObserved Q L numbered extras (ctx.relabel j) (parentTy.relabel j) (h.relabel j) (t.relabel j)
        (k.relabel j) (fixed.relabel j) (front.relabel j) (tail.relabel j) (child.relabel j) (value.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (slotObserved Q L numbered extras ctx parentTy h t k fixed front tail child value).subst (fun a => emb (.var (j a))) = _
  rw [slotObservedSubst]
  simp only [← termRelabelAsSubst]

theorem slotMotiveWitness (Q L : LogicLineages.ComputabilityKnowledge.GorbowPRProgram.Program 3)
    (numbered extras : Bool) (ctx parentTy h t k fixed front tail value child : OTerm α) :
    motiveAt (slotMotive Q L numbered extras ctx parentTy h t k fixed front tail value) child =
      slotObserved Q L numbered extras ctx parentTy h t k fixed front tail child value := by
  unfold motiveAt slotMotive instantiate
  rw [bindEmbedding,slotObservedSubst]
  simp only [liftBind,varBind]

theorem slotMotiveRename {β : Type} (Q L : LogicLineages.ComputabilityKnowledge.GorbowPRProgram.Program 3)
    (numbered extras : Bool) (ctx parentTy h t k fixed front tail value : OTerm α) (j : α → β) :
    motiveRename (slotMotive Q L numbered extras ctx parentTy h t k fixed front tail value) j =
      slotMotive Q L numbered extras (ctx.relabel j) (parentTy.relabel j) (h.relabel j) (t.relabel j)
        (k.relabel j) (fixed.relabel j) (front.relabel j) (tail.relabel j) (value.relabel j) := by
  unfold motiveRename slotMotive
  rw [slotObservedRename]
  simp only [FirstOrder.Language.Term.relabel_relabel,FirstOrder.Language.Term.relabel,Sum.map_inr,id_eq]
  rfl

private theorem rowWitness (Q L : LogicLineages.ComputabilityKnowledge.GorbowPRProgram.Program 3)
    (numbered extras : Bool) (ctx parentTy h t k fixed front tail child value args : OTerm α) :
    instantiate (slotObservationRow Q L numbered extras ctx parentTy h t k fixed front tail child value) (emb args) =
      programGraph sparsePrepend args ![front,rawCons child tail] ⊓
        (windowAt Q ctx parentTy (slotParent numbered extras h t k fixed args) ⊓
          programGraph L value ![ctx,parentTy,slotParent numbered extras h t k fixed args]) := by
  unfold slotObservationRow instantiate
  rw [bindEmbedding]
  simp only [conjunctionSubst,windowAt,windowTape,programSubst,twoSubst,threeSubst,
    slotParentSubst,rawConsSubst,sucSubst,zSubst,liftBind,varBind]

theorem slotObservedIntro (Q L : LogicLineages.ComputabilityKnowledge.GorbowPRProgram.Program 3)
    (numbered extras : Bool) (ctx parentTy h t k fixed front tail child value args : OTerm α)
    (prep : G B Γ sparsePrepend args ![front,rawCons child tail])
    (typed : D B Γ (windowAt Q ctx parentTy (slotParent numbered extras h t k fixed args)))
    (least : G B Γ L value ![ctx,parentTy,slotParent numbered extras h t k fixed args]) :
    D B Γ (slotObserved Q L numbered extras ctx parentTy h t k fixed front tail child value) := by
  apply Nonempty.intro
  apply Derivation.existentialIntroduction (emb args)
  rw [rowWitness]
  exact Derivation.conjunctionIntroduction (Classical.choice prep)
    (Derivation.conjunctionIntroduction (Classical.choice typed) (Classical.choice least))

theorem slotObservedCases (Q L : LogicLineages.ComputabilityKnowledge.GorbowPRProgram.Program 3)
    (numbered extras : Bool) (ctx parentTy h t k fixed front tail child value : OTerm α) (goal : Formula α)
    (held : D B Γ (slotObserved Q L numbered extras ctx parentTy h t k fixed front tail child value))
    (use : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (args : OTerm β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) →
      G B Δ sparsePrepend args ![front.relabel j,rawCons (child.relabel j) (tail.relabel j)] →
      D B Δ (windowAt Q (ctx.relabel j) (parentTy.relabel j)
        (slotParent numbered extras (h.relabel j) (t.relabel j) (k.relabel j) (fixed.relabel j) args)) →
      G B Δ L (value.relabel j) ![ctx.relabel j,parentTy.relabel j,
        slotParent numbered extras (h.relabel j) (t.relabel j) (k.relabel j) (fixed.relabel j) args] →
      D B Δ (goal.relabel j)) : D B Γ goal := by
  let row := slotObservationRow Q L numbered extras ctx parentTy h t k fixed front tail child value
  let Δ := row :: Γ.map weaken
  let j : α → α ⊕ Fin 1 := Sum.inl
  let args : OTerm (α ⊕ Fin 1) := .var (.inr 0)
  have own : Derivation B Δ row := .hypothesis List.mem_cons_self
  obtain ⟨done⟩ := use (α ⊕ Fin 1) j Δ args
    (fun φ h => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨φ,h,rfl⟩))
    ⟨Derivation.conjunctionLeft own⟩
    ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight own)⟩
    ⟨Derivation.conjunctionRight (Derivation.conjunctionRight own)⟩
  exact ⟨Derivation.existentialElimination (Classical.choice held) done⟩

#print axioms slotObservedSubst
#print axioms slotObservedIntro
#print axioms slotObservedCases
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorSlotClassSyntaxProofV1
