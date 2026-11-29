module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeHeterogeneousMatrixTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionScopeProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAdditionLawsProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsBindingProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionClosureSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSourceIntroductionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalStrongInductionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTermSubstitutionProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCertifiedUnionProgressSupportProof

/-! Frozen target SHA-256 `0d5d138ccc1fa270f5b4951a9aa394ed03e5e284b2488e2d3d64081356299f40`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeHeterogeneousMatrixScopeProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAdditionLawsProof (impSubst)
open ID1Completion.InternalClosedPrograms (allBlock)
open ID1Completion.InternalClosedProgramsBindingProof (introduction elimination)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalRawListRecursionSyntaxProof (programSubst consTermSubst emptySubst)
open ID1Completion.InternalRecursionClosureSyntaxProof (allBlockSubst liftedEmbedding conjunctionSubst)
open ID1Completion.InternalRecursionGraphSyntaxProof (liftSubst witnessLift)
open ID1Completion.InternalSourceIntroductionSyntaxProof (termRelabelAsSubst formulaRelabelAsSubst)
open ID1Completion.InternalStrongInduction (below lift)
open ID1Completion.InternalStrongInductionProof (strongInduction)
open ID1Completion.InternalStrongInductionSyntaxProof (belowRename belowElimSyntax)
open ID1Completion.InternalTagArithmeticSyntaxProof (emb bindEmbedding suc z sucSubst zSubst liftBind varBind)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCertifiedUnionProgressSupportProof (keepsComp)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (boundTerm)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionScopeProofV1 (matrixFusionInputsSubst)
open Paper16AccessibilityMilestoneSharedExchangeHeterogeneousMatrixTargetsV1
open Paper16AccessibilityMilestoneStructuralStackExchangeInductionTargetsV1 (ExchangeImagePrograms imageSyntax)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)

attribute [local irreducible] programGraph

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem oneSubst {β : Type} (x : OTerm α) (ts : α → OTerm β) :
    (fun i : Fin 1 => ((![x] : Fin 1 → OTerm α) i).subst ts) = ![x.subst ts] := by
  funext i
  obtain rfl := Fin.eq_zero i
  rfl

private theorem twoSubst {β : Type} (x y : OTerm α) (ts : α → OTerm β) :
    (fun i : Fin 2 => ((![x,y] : Fin 2 → OTerm α) i).subst ts) = ![x.subst ts,y.subst ts] := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)) i

private theorem lawSubst {β : Type} (P : ExchangeImagePrograms) (R : Bool → Program 2)
    (flag : Bool) (a b raw : OTerm α) (v : Fin 3 → OTerm α) (ts : α → OTerm β) :
    (matrixRelationLaw P R flag a b raw v).subst (fun x => emb (ts x)) =
      matrixRelationLaw P R flag (a.subst ts) (b.subst ts) (raw.subst ts)
        (fun i => (v i).subst ts) := by
  cases flag <;>
    simp only [matrixRelationLaw,impSubst,conjunctionSubst,unary,matrixColumnReport,imageRelation,
      Bool.false_eq_true,if_false,if_true,programSubst,oneSubst,twoSubst,matrixFusionInputsSubst,sucSubst,zSubst]

private theorem blockSubst {β : Type} (P : ExchangeImagePrograms) (R : Bool → Program 2)
    (flag : Bool) (a b raw : OTerm α) (ts : α → OTerm β) :
    (allBlock (matrixRelationBody P R flag a b raw)).subst (fun x => emb (ts x)) =
      allBlock (matrixRelationBody P R flag (a.subst ts) (b.subst ts) (raw.subst ts)) := by
  rw [allBlockSubst,liftedEmbedding]
  simp only [matrixRelationBody,lawSubst,liftSubst,FirstOrder.Language.Term.subst,Sum.elim_inr]

private theorem atSubst {β : Type} (P : ExchangeImagePrograms) (R : Bool → Program 2)
    (a b raw : OTerm α) (ts : α → OTerm β) :
    (matrixRelationAt P R a b raw).subst (fun x => emb (ts x)) =
      matrixRelationAt P R (a.subst ts) (b.subst ts) (raw.subst ts) := by
  simp only [matrixRelationAt,conjunctionSubst,blockSubst]

private theorem atRename {β : Type} (P : ExchangeImagePrograms) (R : Bool → Program 2)
    (a b raw : OTerm α) (j : α → β) :
    (matrixRelationAt P R a b raw).relabel j =
      matrixRelationAt P R (a.relabel j) (b.relabel j) (raw.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (matrixRelationAt P R a b raw).subst (fun x => emb (.var (j x))) = _
  rw [atSubst]
  simp only [← termRelabelAsSubst]

private theorem predicateRename {β : Type} (P : ExchangeImagePrograms) (R : Bool → Program 2)
    (a b : OTerm α) (j : α → β) :
    (matrixRelationPredicate P R a b).relabel (Sum.map j id) =
      matrixRelationPredicate P R (a.relabel j) (b.relabel j) := by
  unfold matrixRelationPredicate
  rw [atRename]
  simp only [Term.relabel_relabel] <;> rfl

theorem matrixRelationBeforeRename {β : Type} (P : ExchangeImagePrograms) (R : Bool → Program 2)
    (a b raw : OTerm α) (j : α → β) :
    (matrixRelationBefore P R a b raw).relabel j =
      matrixRelationBefore P R (a.relabel j) (b.relabel j) (raw.relabel j) := by
  unfold matrixRelationBefore
  rw [belowRename,predicateRename]

private theorem predicateInstantiate (P : ExchangeImagePrograms) (R : Bool → Program 2)
    (a b raw : OTerm α) :
    instantiate (matrixRelationPredicate P R a b) (emb raw) = matrixRelationAt P R a b raw := by
  rw [matrixRelationPredicate,instantiate,bindEmbedding,atSubst]
  simp only [liftBind,varBind]

theorem boundRelationRename {F : Program 3} {R : Bool → Program 2} {a b : OTerm α}
    {β : Type} (j : α → β) (Δ : List (Formula β)) (keep : ∀ φ ∈ Γ, φ.relabel j ∈ Δ)
    (h : BoundMatrixRelationAt F R B Γ a b) :
    BoundMatrixRelationAt F R B Δ (a.relabel j) (b.relabel j) := by
  intro γ k Θ depth ty idx x y stay ran₁ ran₂
  exact h γ (k ∘ j) Θ depth ty idx x y (keepsComp Γ Δ Θ j k keep stay)
    (by simpa only [Term.relabel_relabel] using ran₁)
    (by simpa only [Term.relabel_relabel] using ran₂)

private theorem witnessLaw (P : ExchangeImagePrograms) (R : Bool → Program 2)
    (flag : Bool) (a b raw : OTerm α) (v : Fin 3 → OTerm α) :
    (matrixRelationBody P R flag a b raw).subst (Sum.elim FirstOrder.Language.Term.var (fun i => emb (v i))) =
      matrixRelationLaw P R flag a b raw v := by
  have same : Sum.elim FirstOrder.Language.Term.var (fun i => emb (v i)) =
      (fun x => emb (Sum.elim FirstOrder.Language.Term.var v x)) := by
    funext x
    cases x <;> rfl
  rw [same]
  simp only [matrixRelationBody,lawSubst,witnessLift,FirstOrder.Language.Term.subst,Sum.elim_inr] <;> rfl

private theorem applyAt (P : ExchangeImagePrograms) (R : Bool → Program 2)
    (flag : Bool) (a b raw depth x y : OTerm α)
    (here : D B Γ (matrixRelationAt P R a b raw))
    (shape : D B Γ (unary (imageSyntax P flag) (suc z) raw))
    (ran₁ : D B Γ (matrixColumnReport flag P.bound a depth raw x))
    (ran₂ : D B Γ (matrixColumnReport flag P.bound b depth raw y)) :
    D B Γ (imageRelation R flag x y) := by
  obtain ⟨h⟩ := here
  let tape : Fin 3 → OTerm α := ![depth,x,y]
  have law : D B Γ (allBlock (matrixRelationBody P R flag a b raw)) := by
    cases flag
    · exact ⟨Derivation.conjunctionRight h⟩
    · exact ⟨Derivation.conjunctionLeft h⟩
  obtain ⟨opened⟩ := elimination B α 3 Γ (matrixRelationBody P R flag a b raw)
    (fun i => emb (tape i)) law
  rw [witnessLaw] at opened
  obtain ⟨valid⟩ := shape
  obtain ⟨left⟩ := ran₁
  obtain ⟨right⟩ := ran₂
  exact ⟨Derivation.implicationElimination opened
    (Derivation.conjunctionIntroduction valid (Derivation.conjunctionIntroduction left right))⟩

theorem exact_PreviousHeterogeneousImage (P : ExchangeImagePrograms) (R : Bool → Program 2)
    (flag : Bool) (a b raw child depth x y : OTerm α)
    (small : D B Γ (ltF child raw)) (earlier : D B Γ (matrixRelationBefore P R a b raw))
    (shape : D B Γ (unary (imageSyntax P flag) (suc z) child))
    (ran₁ : D B Γ (matrixColumnReport flag P.bound a depth child x))
    (ran₂ : D B Γ (matrixColumnReport flag P.bound b depth child y)) :
    D B Γ (imageRelation R flag x y) := by
  obtain ⟨derived⟩ := earlier
  obtain ⟨lt⟩ := small
  have point := Derivation.universalElimination (emb child) derived
  change Derivation B Γ (instantiate ((ltF (.var (.inr 0)) (raw.relabel Sum.inl)).imp
    (matrixRelationPredicate P R a b)) (emb child)) at point
  rw [belowElimSyntax,predicateInstantiate] at point
  exact applyAt P R flag a b child depth x y ⟨Derivation.implicationElimination point lt⟩ shape ran₁ ran₂

private theorem blockStep (P : ExchangeImagePrograms) (R : Bool → Program 2)
    (congruence : MatrixRelationCongruence R) (flag : Bool) (a b raw : OTerm α)
    (step : HeterogeneousMatrixStep) (bound : BoundMatrixRelationAt P.bound R B Γ a b)
    (earlier : D B Γ (matrixRelationBefore P R a b raw)) :
    D B Γ (allBlock (matrixRelationBody P R flag a b raw)) := by
  let j : α → α ⊕ Fin 3 := Sum.inl
  let v : Fin 3 → OTerm (α ⊕ Fin 3) := fun i => .var (.inr i)
  let src := a.relabel j
  let dst := b.relabel j
  let term := raw.relabel j
  let need := unary (imageSyntax P flag) (suc z) term ⊓
    (matrixColumnReport flag P.bound src (v 0) term (v 1) ⊓
      matrixColumnReport flag P.bound dst (v 0) term (v 2))
  let Δ := need :: Γ.map (fun f => f.relabel j)
  have keep : ∀ f ∈ Γ, f.relabel j ∈ Δ :=
    fun f h => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f,h,rfl⟩)
  apply introduction B α 3 Γ (matrixRelationBody P R flag a b raw)
  have assume : Derivation B Δ need := .hypothesis List.mem_cons_self
  have premise := Derivation.conjunctionRight assume
  have prev : D B Δ (matrixRelationBefore P R src dst term) := by
    simpa only [matrixRelationBeforeRename,src,dst,term] using renameInto earlier j Δ keep
  obtain ⟨out⟩ := step P R congruence flag B (α ⊕ Fin 3) Δ src dst term (v 0) (v 1) (v 2)
    (boundRelationRename j Δ keep bound) prev ⟨Derivation.conjunctionLeft assume⟩
    ⟨Derivation.conjunctionLeft premise⟩ ⟨Derivation.conjunctionRight premise⟩
  exact ⟨Derivation.implicationIntroduction out⟩

theorem exact_HeterogeneousMatrixInduction
    (step : HeterogeneousMatrixStep) : OpenHeterogeneousMatrixRelation := by
  intro P R congruence flag B α Γ a b raw depth x y bound shape ran₁ ran₂
  let j : α → α ⊕ Fin 1 := Sum.inl
  let liftedA := a.relabel j
  let liftedB := b.relabel j
  let key : OTerm (α ⊕ Fin 1) := .var (.inr 0)
  let motive := matrixRelationPredicate P R a b
  have localStep : D B (below (lift motive) key :: Γ.map weaken) motive := by
    change D B (below ((matrixRelationPredicate P R a b).relabel (Sum.map j id)) key ::
      Γ.map weaken) (matrixRelationAt P R liftedA liftedB key)
    rw [predicateRename]
    let Δ := matrixRelationBefore P R liftedA liftedB key :: Γ.map weaken
    have keep : ∀ f ∈ Γ, f.relabel j ∈ Δ :=
      fun f h => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f,h,rfl⟩)
    have prev : D B Δ (matrixRelationBefore P R liftedA liftedB key) := ⟨.hypothesis List.mem_cons_self⟩
    have fresh := boundRelationRename j Δ keep bound
    obtain ⟨term⟩ := blockStep P R congruence true liftedA liftedB key step fresh prev
    obtain ⟨args⟩ := blockStep P R congruence false liftedA liftedB key step fresh prev
    exact ⟨Derivation.conjunctionIntroduction term args⟩
  obtain ⟨all⟩ := strongInduction motive localStep
  have here := Derivation.universalElimination (emb raw) all
  change Derivation B Γ (instantiate (matrixRelationPredicate P R a b) (emb raw)) at here
  rw [predicateInstantiate] at here
  exact applyAt P R flag a b raw depth x y ⟨here⟩ shape ran₁ ran₂

#print axioms exact_PreviousHeterogeneousImage
#print axioms exact_HeterogeneousMatrixInduction

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeHeterogeneousMatrixScopeProofV1
