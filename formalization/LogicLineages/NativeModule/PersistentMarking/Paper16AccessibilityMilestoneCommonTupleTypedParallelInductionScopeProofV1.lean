module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleTypedParallelInductionTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRoundObservationSyntaxProof
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionScopeProofV1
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
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawRunShapeMotiveProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof


/-! Frozen targetc157164a8084caccaa877faa6b65ce1c50024319db73e2a6882aadbb419f797a. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleTypedParallelInductionScopeProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalClosedProgramsBindingProof (introduction elimination)
open ID1Completion.InternalStrongInduction (below lift)
open ID1Completion.InternalStrongInductionProof (strongInduction)
open ID1Completion.InternalStrongInductionSyntaxProof (belowRename belowElimSyntax belowInstantiate)
open ID1Completion.InternalTagArithmeticSyntaxProof (emb bindEmbedding sucSubst zSubst varBind eqn suc z)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm)
open ID1Completion.InternalRecursionClosureSyntaxProof (allBlockSubst liftedEmbedding conjunctionSubst)
open ID1Completion.InternalRawListRecursionSyntaxProof (programSubst)
open ID1Completion.InternalRecursionGraphSyntaxProof (witnessLift liftSubst)
open ID1Completion.InternalSourceIntroductionSyntaxProof (formulaRelabelAsSubst termRelabelAsSubst)
open ID1Completion.InternalAdditionLawsProof (impSubst addSubst)
open ID1Completion.InternalMultiplicationLawsProof (mulSubst)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof (unarySubst)
open NumberedWindowInternalSparseRawRunShapeMotiveProof (pairSubst)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionScopeProofV1 (matrixFusionInputsSubst)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)
open Paper16AccessibilityMilestoneStructuralStackExchangeLambdaImageTargetsV1 (rawExchangeImage)
open Paper16AccessibilityMilestoneStructuralStackExchangeInductionTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open Paper16AccessibilityMilestoneCommonTupleTypedParallelInductionTargetsV1
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open Paper16AccessibilityMilestoneSharedExchangeHeterogeneousMatrixTargetsV1 (imageRelation)
open Paper16AccessibilityMilestoneSharedExchangeParallelRelationTargetsV2 (parallelRelation)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andI andL andR)

private theorem twoSubst {β : Type} (x y : OTerm α) (ts : α → OTerm β) :
    (fun i : Fin 2 => ((![x,y] : Fin 2 → OTerm α) i).subst ts) = ![x.subst ts,y.subst ts] := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)) i

private theorem threeSubst {β : Type} (x y z : OTerm α) (ts : α → OTerm β) :
    (fun i : Fin 3 => ((![x,y,z] : Fin 3 → OTerm α) i).subst ts) =
      ![x.subst ts,y.subst ts,z.subst ts] := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j))) i

private theorem lawSubst {β : Type} (Q L : Program 3) (X : Program 2)
    (key : OTerm α) (v : Fin 5 → OTerm α) (ts : α → OTerm β) :
    (typedParallelLaw Q L X key v).subst (fun a => emb (ts a)) =
      typedParallelLaw Q L X (key.subst ts) (fun i => (v i).subst ts) := by
  simp only [typedParallelLaw,typedParallelBefore,impSubst,conjunctionSubst,
    ID1Completion.InternalTagArithmeticSyntaxProof.eqnSubst,pairTerm,addSubst,mulSubst,pairSubst,windowAt,imageRelation,
    programSubst,twoSubst,threeSubst,sucSubst,zSubst]

private theorem atSubst {β : Type} (Q L : Program 3) (X : Program 2)
    (key : OTerm α) (ts : α → OTerm β) :
    (typedParallelAt Q L X key).subst (fun a => emb (ts a)) = typedParallelAt Q L X (key.subst ts) := by
  unfold typedParallelAt typedParallelBody
  rw [allBlockSubst,liftedEmbedding,lawSubst]
  simp only [liftSubst,FirstOrder.Language.Term.subst,Sum.elim_inr]

private theorem atRename {β : Type} (Q L : Program 3) (X : Program 2)
    (key : OTerm α) (j : α → β) :
    (typedParallelAt Q L X key).relabel j = typedParallelAt Q L X (key.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (typedParallelAt Q L X key).subst (fun a => emb (.var (j a))) = _
  rw [atSubst]
  simp only [← termRelabelAsSubst]

theorem typedParallelBelowRename {β : Type} (Q L : Program 3) (X : Program 2)
    (key : OTerm α) (j : α → β) :
    (typedParallelBelow Q L X key).relabel j = typedParallelBelow Q L X (key.relabel j) := by
  unfold typedParallelBelow
  rw [belowRename]
  unfold typedParallelPredicate
  rw [atRename]
  rfl

private theorem instantiateAt (Q L : Program 3) (X : Program 2) (key : OTerm α) :
    instantiate (typedParallelPredicate Q L X) (emb key) = typedParallelAt Q L X key := by
  rw [typedParallelPredicate,instantiate,bindEmbedding,atSubst]
  simp only [varBind]

private theorem predicateLift (Q L : Program 3) (X : Program 2) :
    lift (typedParallelPredicate Q L X (α := α)) = typedParallelPredicate Q L X (α := α ⊕ Fin 1) := by
  unfold lift typedParallelPredicate
  rw [atRename]
  rfl

theorem typedParallelMoveBelow (Q L : Program 3) (X : Program 2) (old new : OTerm α)
    (same : D B Γ (eqn old new)) (earlier : D B Γ (typedParallelBelow Q L X old)) :
    D B Γ (typedParallelBelow Q L X new) := by
  let formula : Formula (α ⊕ Fin 1) := below (lift (typedParallelPredicate Q L X)) (.var (.inr 0))
  have inst (key : OTerm α) : instantiate formula (emb key) = typedParallelBelow Q L X key :=
    belowInstantiate (typedParallelPredicate Q L X) key
  obtain ⟨e⟩ := same
  obtain ⟨d⟩ := earlier
  have first : Derivation B Γ (instantiate formula (emb old)) := by rw [inst]; exact d
  have next := Derivation.equalityElimination formula (emb old) (emb new) e first
  exact ⟨by simpa only [inst] using next⟩

private theorem lawWitness (Q L : Program 3) (X : Program 2) (key : OTerm α) (v : Fin 5 → OTerm α) :
    (typedParallelBody Q L X key).subst (Sum.elim FirstOrder.Language.Term.var (fun i => emb (v i))) =
      typedParallelLaw Q L X key v := by
  have embTape : Sum.elim FirstOrder.Language.Term.var (fun i => emb (v i)) =
      (fun a => emb (Sum.elim FirstOrder.Language.Term.var v a)) := by
    funext a
    cases a <;> rfl
  rw [embTape]
  simp only [typedParallelBody,lawSubst,witnessLift,FirstOrder.Language.Term.subst,Sum.elim_inr]

private theorem atUse (Q L : Program 3) (X : Program 2) (key : OTerm α) (v : Fin 5 → OTerm α)
    (held : D B Γ (typedParallelAt Q L X key)) : D B Γ (typedParallelLaw Q L X key v) := by
  obtain ⟨law⟩ := elimination B α 5 Γ (typedParallelBody Q L X key) (fun i => emb (v i)) held
  rw [lawWitness] at law
  exact ⟨law⟩

private theorem applyAt (Q L : Program 3) (X : Program 2) (ctx ty q r m : OTerm α)
    (held : D B Γ (typedParallelAt Q L X (pairTerm q r)))
    (leftQ : D B Γ (windowAt Q ctx ty q)) (rightQ : D B Γ (windowAt Q ctx ty r))
    (related : D B Γ (imageRelation (parallelRelation X) true q r))
    (source : G B Γ L (suc m) ![ctx,ty,q]) : G B Γ L (suc m) ![ctx,ty,r] := by
  obtain ⟨use⟩ := atUse Q L X (pairTerm q r) ![ctx,ty,q,r,m] held
  have pack := andI (show D B Γ (eqn (pairTerm q r) (pairTerm q r)) from ⟨refl _⟩)
    (andI leftQ (andI rightQ (andI related source)))
  exact ⟨Derivation.implicationElimination use (Classical.choice pack)⟩

theorem exact_PreviousTypedParallelLeast : PreviousTypedParallelLeast := by
  intro Q L X B α Γ key ctx ty q r m lower earlier leftQ rightQ related source
  obtain ⟨all⟩ := earlier
  obtain ⟨less⟩ := lower
  have atPair := Derivation.universalElimination (emb (pairTerm q r)) all
  change Derivation B Γ (instantiate
    ((ltF (.var (.inr 0)) (key.relabel Sum.inl)).imp (typedParallelPredicate Q L X)) (emb (pairTerm q r))) at atPair
  rw [belowElimSyntax,instantiateAt] at atPair
  exact applyAt Q L X ctx ty q r m ⟨Derivation.implicationElimination atPair less⟩ leftQ rightQ related source

private theorem blockStep (Q L : Program 3) (X : Program 2) (key : OTerm α)
    (step : TypedParallelStep Q L X) (earlier : D B Γ (typedParallelBelow Q L X key)) :
    D B Γ (typedParallelAt Q L X key) := by
  let j : α → α ⊕ Fin 5 := Sum.inl
  let Δ := Γ.map (fun f => f.relabel j)
  let v : Fin 5 → OTerm (α ⊕ Fin 5) := fun i => .var (.inr i)
  apply introduction B α 5 Γ (typedParallelBody Q L X key)
  let premise := typedParallelBefore Q L X (key.relabel j) v
  have keep : ∀ f ∈ Γ, f.relabel j ∈ premise :: Δ :=
    fun f h => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f,h,rfl⟩)
  have prev : D B (premise :: Δ) (typedParallelBelow Q L X (key.relabel j)) := by
    simpa only [typedParallelBelowRename] using renameInto earlier j (premise :: Δ) keep
  have src : Derivation B (premise :: Δ) premise := .hypothesis List.mem_cons_self
  have reverseRank : D B (premise :: Δ) (eqn (key.relabel j) (pairTerm (v 2) (v 3))) :=
    ⟨symm (Derivation.conjunctionLeft src)⟩
  have same := typedParallelMoveBelow Q L X (key.relabel j) (pairTerm (v 2) (v 3)) reverseRank prev
  have facts : D B (premise :: Δ) _ := ⟨Derivation.conjunctionRight src⟩
  obtain ⟨out⟩ := step B (α ⊕ Fin 5) (premise :: Δ) (v 0) (v 1) (v 2) (v 3) (v 4) same
    (andL facts) (andL (andR facts)) (andL (andR (andR facts))) (andR (andR (andR facts)))
  exact ⟨Derivation.implicationIntroduction out⟩

theorem exact_TypedParallelFromStep : TypedParallelFromStep := by
  intro Q L X step B α Γ ctx ty q r m leftQ rightQ related source
  let motive := typedParallelPredicate Q L X (α := α)
  let key : OTerm (α ⊕ Fin 1) := .var (.inr 0)
  have localStep : D B (below (lift motive) key :: Γ.map weaken) motive := by
    change D B (below (lift (typedParallelPredicate Q L X (α := α))) key :: Γ.map weaken) (typedParallelAt Q L X key)
    rw [predicateLift]
    let Δ := typedParallelBelow Q L X key :: Γ.map weaken
    exact blockStep Q L X key step ⟨Derivation.hypothesis List.mem_cons_self⟩
  obtain ⟨all⟩ := strongInduction motive localStep
  have here := Derivation.universalElimination (emb (pairTerm q r)) all
  change Derivation B Γ (instantiate (typedParallelPredicate Q L X) (emb (pairTerm q r))) at here
  rw [instantiateAt] at here
  exact applyAt Q L X ctx ty q r m ⟨here⟩ leftQ rightQ related source

#print axioms exact_PreviousTypedParallelLeast
#print axioms exact_TypedParallelFromStep

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleTypedParallelInductionScopeProofV1
