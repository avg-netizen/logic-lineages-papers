module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorListInductionTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorSlotClassSyntaxProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsBindingProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalStrongInductionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalStrongInductionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionClosureSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSourceIntroductionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAdditionLawsProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalMultiplicationLawsProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalQuotientComparisonSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawRunShapeMotiveProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePassWindowSyntaxProof

/-! Frozen target SHA-256 `5472d6fc3914cd5173051ec56bf89d66388ed5601be1c682986520dca53c9220`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorListInductionScopeProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalClosedProgramsBindingProof (introduction elimination)
open ID1Completion.InternalStrongInduction (below lift)
open ID1Completion.InternalStrongInductionProof (strongInduction)
open ID1Completion.InternalStrongInductionSyntaxProof (belowSubst belowRename belowElimSyntax)
open ID1Completion.InternalTagArithmeticSyntaxProof (emb bindEmbedding sucSubst zSubst varBind eqn suc z)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open ID1Completion.InternalRecursionClosureSyntaxProof (allBlockSubst liftedEmbedding conjunctionSubst)
open ID1Completion.InternalRawListRecursionSyntaxProof (programSubst consTermSubst emptySubst)
open ID1Completion.InternalRecursionGraphSyntaxProof (witnessLift liftSubst)
open ID1Completion.InternalSourceIntroductionSyntaxProof (formulaRelabelAsSubst termRelabelAsSubst)
open ID1Completion.InternalAdditionLawsProof (impSubst addSubst)
open ID1Completion.InternalMultiplicationLawsProof (mulSubst)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalSparseRawRunShapeMotiveProof (pairSubst)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open Paper16AccessibilityMilestoneCommonTupleTypedParallelInductionTargetsV1
open Paper16AccessibilityMilestoneSharedExchangeParallelRelationTargetsV2 (parallelRelation)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andI)


open ID1Completion.InternalApplicationCertificateConstructors (graph2)
open ID1Completion.InternalQuotientComparisonSyntaxProof (orderSubst)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePassWindowSyntaxProof (windowSubst)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicTargetsV1 (lexicalWindowReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (LexicalPrograms lexicalReport)
open Paper16AccessibilityMilestoneCommonTupleConstructorListInductionTargetsV1
open Paper16AccessibilityMilestoneCommonTupleConstructorSlotClassSyntaxProofV1 (slotParentSubst)
open Paper16AccessibilityMilestoneCommonTupleConstructorSlotTargetsV1 (slotParent)
open Paper16AccessibilityMilestoneSharedExchangeHeterogeneousMatrixTargetsV1 (imageRelation)

private theorem twoSubst {β : Type} (x y : OTerm α) (ts : α → OTerm β) :
    (fun i : Fin 2 => ((![x,y] : Fin 2 → OTerm α) i).subst ts) = ![x.subst ts,y.subst ts] := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)) i

private theorem threeSubst {β : Type} (x y z : OTerm α) (ts : α → OTerm β) :
    (fun i : Fin 3 => ((![x,y,z] : Fin 3 → OTerm α) i).subst ts) =
      ![x.subst ts,y.subst ts,z.subst ts] := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j))) i

private theorem parallelLawSubst {β : Type} (Q L : Program 3) (X : Program 2)
    (key : OTerm α) (v : Fin 5 → OTerm α) (ts : α → OTerm β) :
    (typedParallelLaw Q L X key v).subst (fun a => emb (ts a)) =
      typedParallelLaw Q L X (key.subst ts) (fun i => (v i).subst ts) := by
  simp only [typedParallelLaw,typedParallelBefore,impSubst,conjunctionSubst,
    ID1Completion.InternalTagArithmeticSyntaxProof.eqnSubst,pairTerm,addSubst,mulSubst,pairSubst,windowAt,imageRelation,
    programSubst,twoSubst,threeSubst,sucSubst,zSubst]

private theorem parallelAtSubst {β : Type} (Q L : Program 3) (X : Program 2)
    (key : OTerm α) (ts : α → OTerm β) :
    (typedParallelAt Q L X key).subst (fun a => emb (ts a)) = typedParallelAt Q L X (key.subst ts) := by
  unfold typedParallelAt typedParallelBody
  rw [allBlockSubst,liftedEmbedding,parallelLawSubst]
  simp only [liftSubst,FirstOrder.Language.Term.subst,Sum.elim_inr]

private theorem parallelBelowSubst {β : Type} (Q L : Program 3) (Raw : Program 2)
    (key : OTerm α) (ts : α → OTerm β) :
    (typedParallelBelow Q L Raw key).subst (fun i => emb (ts i)) =
      typedParallelBelow Q L Raw (key.subst ts) := by
  unfold typedParallelBelow
  rw [belowSubst]
  unfold typedParallelPredicate
  rw [parallelAtSubst]
  rfl

private theorem lexicalSubst {β : Type} (P : LexicalPrograms) (ctx raw ty : OTerm α) (ts : α → OTerm β) :
    (lexicalReport P ctx raw ty).subst (fun a => emb (ts a)) =
      lexicalReport P (ctx.subst ts) (raw.subst ts) (ty.subst ts) := by
  simp only [lexicalReport,lexicalWindowReport,graph2,programSubst,consTermSubst,emptySubst,sucSubst]

private theorem factsSubst {β : Type} (Args : LexicalPrograms) (Q L : Program 3) (Raw : Program 2)
    (numbered extras : Bool) (v : Fin 15 → OTerm α) (ts : α → OTerm β) :
    (listFoldFacts Args Q L Raw numbered extras v).subst (fun a => emb (ts a)) =
      listFoldFacts Args Q L Raw numbered extras (fun i => (v i).subst ts) := by
  simp only [listFoldFacts,parallelBelowSubst,conjunctionSubst,orderSubst,pairTerm,addSubst,mulSubst,windowSubst,
    slotParentSubst,lexicalSubst,imageRelation,programSubst,twoSubst,threeSubst,sucSubst,zSubst]

private theorem beforeSubst {β : Type} (Args : LexicalPrograms) (Q L : Program 3) (Raw : Program 2)
    (numbered extras : Bool) (key : OTerm α) (v : Fin 15 → OTerm α) (ts : α → OTerm β) :
    (listFoldBefore Args Q L Raw numbered extras key v).subst (fun a => emb (ts a)) =
      listFoldBefore Args Q L Raw numbered extras (key.subst ts) (fun i => (v i).subst ts) := by
  simp only [listFoldBefore,conjunctionSubst,ID1Completion.InternalTagArithmeticSyntaxProof.eqnSubst,
    pairTerm,addSubst,mulSubst,factsSubst]

private theorem lawSubst {β : Type} (Args : LexicalPrograms) (Q L : Program 3) (Raw : Program 2)
    (numbered extras : Bool) (key : OTerm α) (v : Fin 15 → OTerm α) (ts : α → OTerm β) :
    (listFoldLaw Args Q L Raw numbered extras key v).subst (fun a => emb (ts a)) =
      listFoldLaw Args Q L Raw numbered extras (key.subst ts) (fun i => (v i).subst ts) := by
  simp only [listFoldLaw,impSubst,beforeSubst,programSubst,threeSubst,slotParentSubst,sucSubst]

theorem listFoldFactsRename {β : Type} (Args : LexicalPrograms) (Q L : Program 3) (Raw : Program 2)
    (numbered extras : Bool) (v : Fin 15 → OTerm α) (j : α → β) :
    (listFoldFacts Args Q L Raw numbered extras v).relabel j =
      listFoldFacts Args Q L Raw numbered extras (fun i => (v i).relabel j) := by
  rw [formulaRelabelAsSubst]
  change (listFoldFacts Args Q L Raw numbered extras v).subst (fun a => emb (.var (j a))) = _
  rw [factsSubst]
  simp only [← termRelabelAsSubst]

theorem listFoldBeforeRename {β : Type} (Args : LexicalPrograms) (Q L : Program 3) (Raw : Program 2)
    (numbered extras : Bool) (key : OTerm α) (v : Fin 15 → OTerm α) (j : α → β) :
    (listFoldBefore Args Q L Raw numbered extras key v).relabel j =
      listFoldBefore Args Q L Raw numbered extras (key.relabel j) (fun i => (v i).relabel j) := by
  rw [formulaRelabelAsSubst]
  change (listFoldBefore Args Q L Raw numbered extras key v).subst (fun a => emb (.var (j a))) = _
  rw [beforeSubst]
  simp only [← termRelabelAsSubst]

private theorem atSubst {β : Type} (Args : LexicalPrograms) (Q L : Program 3) (Raw : Program 2)
    (numbered extras : Bool) (key : OTerm α) (ts : α → OTerm β) :
    (listFoldAt Args Q L Raw numbered extras key).subst (fun a => emb (ts a)) =
      listFoldAt Args Q L Raw numbered extras (key.subst ts) := by
  unfold listFoldAt listFoldBody
  rw [allBlockSubst,liftedEmbedding,lawSubst]
  simp only [liftSubst,FirstOrder.Language.Term.subst,Sum.elim_inr]

private theorem atRename {β : Type} (Args : LexicalPrograms) (Q L : Program 3) (Raw : Program 2)
    (numbered extras : Bool) (key : OTerm α) (j : α → β) :
    (listFoldAt Args Q L Raw numbered extras key).relabel j =
      listFoldAt Args Q L Raw numbered extras (key.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (listFoldAt Args Q L Raw numbered extras key).subst (fun a => emb (.var (j a))) = _
  rw [atSubst]
  simp only [← termRelabelAsSubst]

theorem listFoldBelowRename {β : Type} (Args : LexicalPrograms) (Q L : Program 3) (Raw : Program 2)
    (numbered extras : Bool) (key : OTerm α) (j : α → β) :
    (listFoldBelow Args Q L Raw numbered extras key).relabel j =
      listFoldBelow Args Q L Raw numbered extras (key.relabel j) := by
  unfold listFoldBelow
  rw [belowRename]
  unfold listFoldPredicate
  rw [atRename]
  rfl

private theorem instantiateAt (Args : LexicalPrograms) (Q L : Program 3) (Raw : Program 2)
    (numbered extras : Bool) (key : OTerm α) :
    instantiate (listFoldPredicate Args Q L Raw numbered extras) (emb key) =
      listFoldAt Args Q L Raw numbered extras key := by
  rw [listFoldPredicate,instantiate,bindEmbedding,atSubst]
  simp only [varBind]

private theorem predicateLift (Args : LexicalPrograms) (Q L : Program 3) (Raw : Program 2)
    (numbered extras : Bool) :
    lift (listFoldPredicate Args Q L Raw numbered extras (α := α)) =
      listFoldPredicate Args Q L Raw numbered extras (α := α ⊕ Fin 1) := by
  unfold lift listFoldPredicate
  rw [atRename]
  rfl

private theorem lawWitness (Args : LexicalPrograms) (Q L : Program 3) (Raw : Program 2)
    (numbered extras : Bool) (key : OTerm α) (v : Fin 15 → OTerm α) :
    (listFoldBody Args Q L Raw numbered extras key).subst
      (Sum.elim FirstOrder.Language.Term.var (fun i => emb (v i))) =
        listFoldLaw Args Q L Raw numbered extras key v := by
  have embTape : Sum.elim FirstOrder.Language.Term.var (fun i => emb (v i)) =
      (fun a => emb (Sum.elim FirstOrder.Language.Term.var v a)) := by
    funext a
    cases a <;> rfl
  rw [embTape]
  simp only [listFoldBody,lawSubst,witnessLift,FirstOrder.Language.Term.subst,Sum.elim_inr]

private theorem applyAt (Args : LexicalPrograms) (Q L : Program 3) (Raw : Program 2)
    (numbered extras : Bool) (v : Fin 15 → OTerm α)
    (held : D B Γ (listFoldAt Args Q L Raw numbered extras (pairTerm (v 8) (v 9))))
    (facts : D B Γ (listFoldFacts Args Q L Raw numbered extras v)) :
    G B Γ L (suc (v 14)) ![v 0,v 1,slotParent numbered extras (v 2) (v 3) (v 4) (v 5) (v 11)] := by
  let key := pairTerm (v 8) (v 9)
  obtain ⟨law⟩ := elimination B α 15 Γ (listFoldBody Args Q L Raw numbered extras key) (fun i => emb (v i)) held
  rw [lawWitness] at law
  have packed : D B Γ (listFoldBefore Args Q L Raw numbered extras key v) :=
    andI (show D B Γ (eqn key key) from ⟨refl _⟩) facts
  obtain ⟨assembled⟩ := packed
  exact ⟨Derivation.implicationElimination law assembled⟩

theorem exact_PreviousConstructorList : PreviousConstructorList := by
  intro Args Q L Raw numbered extras B α Γ key v lower earlier facts
  let actual := pairTerm (v 8) (v 9)
  obtain ⟨all⟩ := earlier
  obtain ⟨less⟩ := lower
  have atPair := Derivation.universalElimination (emb actual) all
  change Derivation B Γ (instantiate ((ltF (.var (.inr 0)) (key.relabel Sum.inl)).imp
    (listFoldPredicate Args Q L Raw numbered extras)) (emb actual)) at atPair
  rw [belowElimSyntax,instantiateAt] at atPair
  exact applyAt Args Q L Raw numbered extras v ⟨Derivation.implicationElimination atPair less⟩ facts

private theorem blockStep (Args : LexicalPrograms) (Q L : Program 3) (Raw : Program 2)
    (numbered extras : Bool) (key : OTerm α)
    (step : ConstructorListStep Args Q L Raw numbered extras)
    (earlier : D B Γ (listFoldBelow Args Q L Raw numbered extras key)) :
    D B Γ (listFoldAt Args Q L Raw numbered extras key) := by
  let j : α → α ⊕ Fin 15 := Sum.inl
  let Δ := Γ.map (fun f => f.relabel j)
  let v : Fin 15 → OTerm (α ⊕ Fin 15) := fun i => .var (.inr i)
  apply introduction B α 15 Γ (listFoldBody Args Q L Raw numbered extras key)
  let premise := listFoldBefore Args Q L Raw numbered extras (key.relabel j) v
  have keep : ∀ f ∈ Γ, f.relabel j ∈ premise :: Δ :=
    fun f h => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f,h,rfl⟩)
  have prev : D B (premise :: Δ) (listFoldBelow Args Q L Raw numbered extras (key.relabel j)) := by
    simpa only [listFoldBelowRename] using renameInto earlier j (premise :: Δ) keep
  have src : Derivation B (premise :: Δ) premise := .hypothesis List.mem_cons_self
  obtain ⟨out⟩ := step B (α ⊕ Fin 15) (premise :: Δ) (key.relabel j) v prev ⟨src⟩
  exact ⟨Derivation.implicationIntroduction out⟩

theorem exact_ConstructorListFromStep : ConstructorListFromStep := by
  intro Args Q L Raw numbered extras step B α Γ v facts
  let motive := listFoldPredicate Args Q L Raw numbered extras (α := α)
  let key : OTerm (α ⊕ Fin 1) := .var (.inr 0)
  have localStep : D B (below (lift motive) key :: Γ.map weaken) motive := by
    change D B (below (lift (listFoldPredicate Args Q L Raw numbered extras (α := α))) key :: Γ.map weaken)
      (listFoldAt Args Q L Raw numbered extras key)
    rw [predicateLift]
    exact blockStep Args Q L Raw numbered extras key step ⟨Derivation.hypothesis List.mem_cons_self⟩
  obtain ⟨all⟩ := strongInduction motive localStep
  let actual := pairTerm (v 8) (v 9)
  have here := Derivation.universalElimination (emb actual) all
  change Derivation B Γ (instantiate (listFoldPredicate Args Q L Raw numbered extras) (emb actual)) at here
  rw [instantiateAt] at here
  exact applyAt Args Q L Raw numbered extras v ⟨here⟩ facts

#print axioms listFoldBelowRename
#print axioms listFoldFactsRename
#print axioms listFoldBeforeRename
#print axioms exact_PreviousConstructorList
#print axioms exact_ConstructorListFromStep

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorListInductionScopeProofV1
