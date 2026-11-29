module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneMemoStructuralRefinementTargetsV1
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


/-! Frozen target9278f65a2071e1b565678958246cc31a655661e04b6c821817c17a6d1e40a173. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneMemoStructuralRefinementScopeProofV1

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
open Paper16AccessibilityMilestoneMemoStructuralRefinementTargetsV1
open NumberedWindowInternalSparseRoundObservationSyntaxProof (edgeSubst)

private theorem twoSubst {β : Type} (x y : OTerm α) (ts : α → OTerm β) :
    (fun i : Fin 2 => ((![x,y] : Fin 2 → OTerm α) i).subst ts) = ![x.subst ts,y.subst ts] := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)) i

private theorem lawSubst {β : Type} (E : Program 4) (X : Program 2)
    (key : OTerm α) (v : Fin 4 → OTerm α) (ts : α → OTerm β) :
    (refinementLaw E X key v).subst (fun a => emb (ts a)) =
      refinementLaw E X (key.subst ts) (fun i => (v i).subst ts) := by
  simp only [refinementLaw,refinementBefore,impSubst,conjunctionSubst,
    ID1Completion.InternalTagArithmeticSyntaxProof.eqnSubst,pairTerm,addSubst,mulSubst,pairSubst,edgeSubst,
    programSubst,twoSubst,sucSubst,zSubst]

private theorem atSubst {β : Type} (E : Program 4) (X : Program 2)
    (key : OTerm α) (ts : α → OTerm β) :
    (refinementAt E X key).subst (fun a => emb (ts a)) = refinementAt E X (key.subst ts) := by
  unfold refinementAt refinementBody
  rw [allBlockSubst,liftedEmbedding,lawSubst]
  simp only [liftSubst,FirstOrder.Language.Term.subst,Sum.elim_inr]

private theorem atRename {β : Type} (E : Program 4) (X : Program 2)
    (key : OTerm α) (j : α → β) :
    (refinementAt E X key).relabel j = refinementAt E X (key.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (refinementAt E X key).subst (fun a => emb (.var (j a))) = _
  rw [atSubst]
  simp only [← termRelabelAsSubst]

theorem refinementBelowRename {β : Type} (E : Program 4) (X : Program 2)
    (key : OTerm α) (j : α → β) :
    (refinementBelow E X key).relabel j = refinementBelow E X (key.relabel j) := by
  unfold refinementBelow
  rw [belowRename]
  unfold refinementPredicate
  rw [atRename]
  rfl

private theorem instantiateAt (E : Program 4) (X : Program 2) (key : OTerm α) :
    instantiate (refinementPredicate E X) (emb key) = refinementAt E X key := by
  rw [refinementPredicate,instantiate,bindEmbedding,atSubst]
  simp only [varBind]

private theorem predicateLift (E : Program 4) (X : Program 2) :
    lift (refinementPredicate E X (α := α)) = refinementPredicate E X (α := α ⊕ Fin 1) := by
  unfold lift refinementPredicate
  rw [atRename]
  rfl

theorem refinementMoveBelow (E : Program 4) (X : Program 2) (old new : OTerm α)
    (same : D B Γ (eqn old new)) (earlier : D B Γ (refinementBelow E X old)) :
    D B Γ (refinementBelow E X new) := by
  let formula : Formula (α ⊕ Fin 1) := below (lift (refinementPredicate E X)) (.var (.inr 0))
  have inst (key : OTerm α) : instantiate formula (emb key) = refinementBelow E X key :=
    belowInstantiate (refinementPredicate E X) key
  obtain ⟨e⟩ := same
  obtain ⟨d⟩ := earlier
  have first : Derivation B Γ (instantiate formula (emb old)) := by rw [inst]; exact d
  have next := Derivation.equalityElimination formula (emb old) (emb new) e first
  exact ⟨by simpa only [inst] using next⟩

private theorem lawWitness (E : Program 4) (X : Program 2) (key : OTerm α) (v : Fin 4 → OTerm α) :
    (refinementBody E X key).subst (Sum.elim FirstOrder.Language.Term.var (fun i => emb (v i))) =
      refinementLaw E X key v := by
  have embTape : Sum.elim FirstOrder.Language.Term.var (fun i => emb (v i)) =
      (fun a => emb (Sum.elim FirstOrder.Language.Term.var v a)) := by
    funext a
    cases a <;> rfl
  rw [embTape]
  simp only [refinementBody,lawSubst,witnessLift,FirstOrder.Language.Term.subst,Sum.elim_inr]

private theorem atUse (E : Program 4) (X : Program 2) (key : OTerm α) (v : Fin 4 → OTerm α)
    (held : D B Γ (refinementAt E X key)) : D B Γ (refinementLaw E X key v) := by
  obtain ⟨law⟩ := elimination B α 4 Γ (refinementBody E X key) (fun i => emb (v i)) held
  rw [lawWitness] at law
  exact ⟨law⟩

private theorem applyAt (E : Program 4) (X : Program 2) (ctx ty q r : OTerm α)
    (held : D B Γ (refinementAt E X (pairTerm q r)))
    (edge : D B Γ (NumberedWindowInternalSparseDirectedSeen.acceptEdge E ctx ty q r)) :
    G B Γ X (suc z) ![q,r] := by
  obtain ⟨use⟩ := atUse E X (pairTerm q r) ![ctx,ty,q,r] held
  obtain ⟨edge⟩ := edge
  exact ⟨Derivation.implicationElimination use
    (Derivation.conjunctionIntroduction (refl (pairTerm q r)) edge)⟩

theorem exact_PreviousMemoRefinement : PreviousMemoRefinement := by
  intro E X B α Γ key ctx ty q r lower earlier edge
  obtain ⟨all⟩ := earlier
  obtain ⟨less⟩ := lower
  have atPair := Derivation.universalElimination (emb (pairTerm q r)) all
  change Derivation B Γ (instantiate
    ((ltF (.var (.inr 0)) (key.relabel Sum.inl)).imp (refinementPredicate E X)) (emb (pairTerm q r))) at atPair
  rw [belowElimSyntax,instantiateAt] at atPair
  exact applyAt E X ctx ty q r ⟨Derivation.implicationElimination atPair less⟩ edge

private theorem blockStep (E : Program 4) (X : Program 2) (key : OTerm α)
    (step : MemoRefinementStep E X) (earlier : D B Γ (refinementBelow E X key)) :
    D B Γ (refinementAt E X key) := by
  let j : α → α ⊕ Fin 4 := Sum.inl
  let Δ := Γ.map (fun f => f.relabel j)
  let v : Fin 4 → OTerm (α ⊕ Fin 4) := fun i => .var (.inr i)
  apply introduction B α 4 Γ (refinementBody E X key)
  let premise := refinementBefore E (key.relabel j) v
  have keep : ∀ f ∈ Γ, f.relabel j ∈ premise :: Δ :=
    fun f h => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f,h,rfl⟩)
  have prev : D B (premise :: Δ) (refinementBelow E X (key.relabel j)) := by
    simpa only [refinementBelowRename] using renameInto earlier j (premise :: Δ) keep
  have src : Derivation B (premise :: Δ) premise := .hypothesis List.mem_cons_self
  have reverseRank : D B (premise :: Δ) (eqn (key.relabel j) (pairTerm (v 2) (v 3))) :=
    ⟨symm (Derivation.conjunctionLeft src)⟩
  have same := refinementMoveBelow E X (key.relabel j) (pairTerm (v 2) (v 3)) reverseRank prev
  obtain ⟨out⟩ := step B (α ⊕ Fin 4) (premise :: Δ) (v 0) (v 1) (v 2) (v 3) same
    ⟨Derivation.conjunctionRight src⟩
  exact ⟨Derivation.implicationIntroduction out⟩

theorem exact_MemoRefinementFromStep : MemoRefinementFromStep := by
  intro E X step B α Γ ctx ty q r edge
  let motive := refinementPredicate E X (α := α)
  let key : OTerm (α ⊕ Fin 1) := .var (.inr 0)
  have localStep : D B (below (lift motive) key :: Γ.map weaken) motive := by
    change D B (below (lift (refinementPredicate E X (α := α))) key :: Γ.map weaken) (refinementAt E X key)
    rw [predicateLift]
    let Δ := refinementBelow E X key :: Γ.map weaken
    exact blockStep E X key step ⟨Derivation.hypothesis List.mem_cons_self⟩
  obtain ⟨all⟩ := strongInduction motive localStep
  have here := Derivation.universalElimination (emb (pairTerm q r)) all
  change Derivation B Γ (instantiate (refinementPredicate E X) (emb (pairTerm q r))) at here
  rw [instantiateAt] at here
  exact applyAt E X ctx ty q r ⟨here⟩ edge

#print axioms exact_PreviousMemoRefinement
#print axioms exact_MemoRefinementFromStep

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneMemoStructuralRefinementScopeProofV1
