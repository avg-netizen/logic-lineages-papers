module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasuredAdmissionTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedGrammarWidthSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePassWindowSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAccessibilityRulesSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionClosureSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSourceIntroductionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAdditionLawsProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasuredAdmissionBindingProofV1
open FirstOrder Language
open LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalStrongInduction (lift)
open ID1Completion.InternalStrongInductionSyntaxProof (belowRename)
open ID1Completion.InternalFiniteBlocks (block)
open ID1Completion.InternalTagArithmeticSyntaxProof (emb bindEmbedding liftBind varBind z suc zSubst sucSubst)
open ID1Completion.InternalRawListRecursionSyntaxProof (programSubst)
open ID1Completion.InternalRecursionClosureSyntaxProof (conjunctionSubst liftedEmbedding)
open ID1Completion.InternalRecursionGraphSyntaxProof (liftSubst witnessLift)
open ID1Completion.InternalGraphCompositionSyntaxProof (bindSubst exsSubst)
open ID1Completion.InternalSourceIntroductionSyntaxProof (formulaRelabelAsSubst termRelabelAsSubst)
open ID1Completion.InternalAccessibilityRulesSyntaxProof (numeralSubst)
open ID1Completion.InternalAdditionLawsProof (impSubst)
open ID1Completion.InternalPairing (pairing)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalCoverSelectedGrammarWidthSyntaxProof (observedSubst)
open NumberedWindowInternalSparsePassWindowSyntaxProof (memberSubst)
open NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof (unarySubst)
open NumberedWindowInternalFactoredAuxOwnCoverTargets (headsTerm typesTerm)
open NumberedWindowInternalChosenAuxMeasureCombineOpenTargets (codePair)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasuredAdmissionTargetsV1
open Paper16AccessibilityMilestoneStructuralStackAdmissionOpenTargetsV1 (valid)

attribute [local irreducible] programGraph
variable {α β : Type}

private theorem pairSubst (p d w : OTerm α) (ts : α → OTerm β) :
    (codePair p d w).subst (fun a => emb (ts a)) = codePair (p.subst ts) (d.subst ts) (w.subst ts) := by
  have tape : (fun i : Fin 2 => ((![d,w] : Fin 2 → OTerm α) i).subst ts) = ![d.subst ts,w.subst ts] := by
    funext i
    exact Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)) i
  change (programGraph pairing p ![d,w]).subst _ = _
  rw [programSubst,tape]

private theorem blockSubst {k : Nat} (phi : Formula (α ⊕ Fin k)) (ts : α → language.Term β) :
    (block phi).subst ts = block (phi.subst (Sum.elim (fun a => (ts a).relabel Sum.inl)
        (fun i => .var (.inr i)))) := by
  unfold block
  rw [exsSubst,bindSubst]

private theorem payloadSubst (F : Program 1) (s : Settings) (term : Bool) (q : OTerm α)
    (vals : Fin 6 → OTerm α) (ts : α → OTerm β) :
    (measuredPayload F s term q vals).subst (fun a => emb (ts a)) =
      measuredPayload F s term (q.subst ts) (fun i => (vals i).subst ts) := by
  cases term <;> unfold measuredPayload <;>
    rw [conjunctionSubst,conjunctionSubst,conjunctionSubst,observedSubst]
  all_goals simp only [unarySubst,pairSubst,memberSubst,headsTerm,typesTerm,numeralSubst,occurrenceColumn,if_pos,if_neg,if_false,if_true,Bool.false_eq_true]

theorem measuredExistsSubst (F : Program 1) (s : Settings) (term : Bool) (q : OTerm α) (ts : α → OTerm β) :
    (measuredExists F s term q).subst (fun a => emb (ts a)) = measuredExists F s term (q.subst ts) := by
  unfold measuredExists measuredMatrix
  rw [blockSubst,liftedEmbedding,payloadSubst]
  simp only [liftSubst,FirstOrder.Language.Term.subst,Sum.elim_inr]

theorem measuredExistsRename (F : Program 1) (s : Settings) (term : Bool) (q : OTerm α) (j : α → β) :
    (measuredExists F s term q).relabel j = measuredExists F s term (q.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (measuredExists F s term q).subst (fun x => emb (.var (j x))) = _
  rw [measuredExistsSubst,← termRelabelAsSubst]

theorem measuredWitness (F : Program 1) (s : Settings) (term : Bool) (q : OTerm α) (vals : Fin 6 → OTerm α) :
    (measuredMatrix F s term q).subst (Sum.elim FirstOrder.Language.Term.var (fun i => emb (vals i))) =
      measuredPayload F s term q vals := by
  have he : Sum.elim FirstOrder.Language.Term.var (fun i => emb (vals i)) = (fun x => emb (Sum.elim FirstOrder.Language.Term.var vals x)) := by
    funext x
    cases x <;> rfl
  rw [he]
  unfold measuredMatrix
  rw [payloadSubst]
  simp only [witnessLift,FirstOrder.Language.Term.subst,Sum.elim_inr]


private theorem validSubst (p : Program 1) (raw : OTerm α) (ts : α → OTerm β) :
    (valid p raw).subst (fun a => emb (ts a)) = valid p (raw.subst ts) := by
  change (NumberedWindowInternalSparsePathEnvelopeTargets.unary p (suc z) raw).subst
    (fun a => emb (ts a)) = _
  simp only [unarySubst,sucSubst,zSubst]
  rfl

private theorem rawSubst (F TermGuard ArgsGuard : Program 1) (s : Settings)
    (q : OTerm α) (ts : α → OTerm β) :
    (atRaw F s TermGuard ArgsGuard q).subst (fun a => emb (ts a)) =
      atRaw F s TermGuard ArgsGuard (q.subst ts) := by
  simp only [atRaw,conjunctionSubst,impSubst,validSubst,measuredExistsSubst]

theorem measuredAtRename (F TermGuard ArgsGuard : Program 1) (s : Settings)
    (q : OTerm α) (j : α → β) :
    (atRaw F s TermGuard ArgsGuard q).relabel j =
      atRaw F s TermGuard ArgsGuard (q.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (atRaw F s TermGuard ArgsGuard q).subst (fun x => emb (.var (j x))) = _
  rw [rawSubst,← termRelabelAsSubst]

theorem measuredMotiveAt (F TermGuard ArgsGuard : Program 1) (s : Settings) (q : OTerm α) :
    instantiate (measureMotive F s TermGuard ArgsGuard) (emb q) = atRaw F s TermGuard ArgsGuard q := by
  simp only [instantiate,bindEmbedding,measureMotive,rawSubst,varBind]

theorem measuredMotiveLift (F TermGuard ArgsGuard : Program 1) (s : Settings) :
    lift (measureMotive (α := α) F s TermGuard ArgsGuard) =
      measureMotive (α := α ⊕ Fin 1) F s TermGuard ArgsGuard := by
  unfold lift measureMotive
  rw [measuredAtRename]
  rfl

theorem measuredBelowRename (F TermGuard ArgsGuard : Program 1) (s : Settings)
    (q : OTerm α) (j : α → β) :
    (measuredBelow F s TermGuard ArgsGuard q).relabel j =
      measuredBelow F s TermGuard ArgsGuard (q.relabel j) := by
  unfold measuredBelow
  rw [belowRename]
  unfold measureMotive
  rw [measuredAtRename]
  rfl

#print axioms measuredExistsRename
#print axioms measuredWitness
#print axioms measuredMotiveAt
#print axioms measuredMotiveLift
#print axioms measuredBelowRename

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasuredAdmissionBindingProofV1
