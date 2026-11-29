module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatBoundedRepackTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipOpenMemberConsProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionClosureSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSourceIntroductionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalFiniteBlocksSubstitutionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalQuotientComparisonSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsBindingProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenAboveSentenceProof

/-! Frozen target 20c3c1042601fbe8ff66073da6d93cedfcbef598d88183d95293aea4b3a1f9c9.
Both actual output reports are universally quantified inside the original list induction. -/
@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatBoundedRepackEntriesProofV1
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
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof (graphRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof (unarySubst)
open Paper16AccessibilityMilestoneCommonTupleStatBoundedRepackTargetsV1
attribute [local irreducible] programGraph

private theorem memberSubst {α β : Type} (code key : OTerm α) (ts : α → OTerm β) :
    (memberGraph code key).subst (fun a => emb (ts a)) = memberGraph (code.subst ts) (key.subst ts) := by
  have tape : (fun i => ((![code,key] : Fin 2 → OTerm α) i).subst ts) = ![code.subst ts,key.subst ts] := by
    funext i
    exact Fin.cases rfl (Fin.cases rfl (fun q => Fin.elim0 q)) i
  simp only [memberGraph,programSubst,tape,sucSubst,zSubst]
theorem entriesClauseSubst {α β : Type} (code cap key : OTerm α) (ts : α → OTerm β) :
    (entriesClause code cap key).subst (fun a => emb (ts a)) =
      entriesClause (code.subst ts) (cap.subst ts) (key.subst ts) := by
  simp only [entriesClause,impSubst,memberSubst,orderSubst,sucSubst]
theorem entriesBelowSubst {α β : Type} (code cap : OTerm α) (ts : α → OTerm β) :
    (entriesBelow code cap).subst (fun a => emb (ts a)) = entriesBelow (code.subst ts) (cap.subst ts) := by
  unfold entriesBelow entriesMatrix
  rw [allBlockSubst,liftedEmbedding]
  simp only [entriesClauseSubst,liftSubst,FirstOrder.Language.Term.subst,Sum.elim_inr]
theorem entriesBelowRename {α β : Type} (code cap : OTerm α) (j : α → β) :
    (entriesBelow code cap).relabel j = entriesBelow (code.relabel j) (cap.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (entriesBelow code cap).subst (fun a => emb (.var (j a))) = _
  rw [entriesBelowSubst]
  simp only [← termRelabelAsSubst]
theorem entriesMatrixWitness {α : Type} (code cap key : OTerm α) :
    (entriesMatrix code cap).subst (Sum.elim FirstOrder.Language.Term.var (fun _ : Fin 1 => emb key)) =
      entriesClause code cap key := by
  have he : Sum.elim FirstOrder.Language.Term.var (fun _ : Fin 1 => emb key) =
      (fun a => emb (Sum.elim FirstOrder.Language.Term.var (fun _ : Fin 1 => key) a)) := by
    funext a
    cases a <;> rfl
  unfold entriesMatrix
  rw [he,entriesClauseSubst]
  simp only [witnessLift,FirstOrder.Language.Term.subst,Sum.elim_inr]
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
theorem entriesBelowUse (code cap key : OTerm α) (held : D B Γ (entriesBelow code cap))
    (member : D B Γ (memberGraph code key)) : D B Γ (ltF key (suc cap)) := by
  have got := actualFiniteUniversalElimination B α 1 Γ (entriesMatrix code cap) (fun _ => emb key) held
  rw [entriesMatrixWitness] at got
  obtain ⟨got⟩ := got
  obtain ⟨member⟩ := member
  exact ⟨Derivation.implicationElimination got member⟩
theorem exact_OpenEntriesBelow : OpenEntriesBelow := by
  intro B α Γ code cap supplier
  apply actualFiniteUniversalIntroduction B α 1 Γ (entriesMatrix code cap)
  let j : α → α ⊕ Fin 1 := Sum.inl
  let key : OTerm (α ⊕ Fin 1) := .var (.inr 0)
  let H := memberGraph (code.relabel j) key
  let Δ := H :: Γ.map (fun f => f.relabel j)
  obtain ⟨bound⟩ := supplier (α ⊕ Fin 1) j Δ key
    (fun f mem => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f,mem,rfl⟩))
    ⟨Derivation.hypothesis List.mem_cons_self⟩
  exact ⟨Derivation.implicationIntroduction bound⟩

theorem entriesBelowCons (n head tail cap : OTerm α)
    (cell : D B Γ (ID1Completion.InternalListCodecSupportProof.consGraph n head tail))
    (held : D B Γ (entriesBelow n cap)) :
    D B Γ (ltF head (suc cap)) ∧ D B Γ (entriesBelow tail cap) := by
  have atHead := entriesBelowUse n cap head held
    (NumberedWindowInternalSparseScratchMembershipOpenMemberConsProof.headMember n head tail head cell
      ⟨ID1Completion.InternalTagArithmeticSupportProof.refl head⟩)
  refine ⟨atHead,exact_OpenEntriesBelow B α Γ tail cap ?_⟩
  intro β j Δ key keep found
  have c := ID1Completion.InternalGraphCompositionFunctionalityProof.renameInto cell j Δ keep
  rw [ID1Completion.InternalListCodecSupportProof.consGraphRename] at c
  have h := ID1Completion.InternalGraphCompositionFunctionalityProof.renameInto held j Δ keep
  rw [entriesBelowRename] at h
  exact entriesBelowUse (n.relabel j) (cap.relabel j) key h
    (NumberedWindowInternalSparseScratchMembershipOpenMemberConsProof.tailMember
      (n.relabel j) (head.relabel j) (tail.relabel j) key c found)
#print axioms entriesBelowUse
#print axioms exact_OpenEntriesBelow
#print axioms entriesBelowCons
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatBoundedRepackEntriesProofV1
