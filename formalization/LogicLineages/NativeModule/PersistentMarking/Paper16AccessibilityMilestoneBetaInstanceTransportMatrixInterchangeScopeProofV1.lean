module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionScopeProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenAboveSentenceProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalStrongInductionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalStrongInductionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsBindingProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionClosureSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSourceIntroductionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAdditionLawsProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeScopeProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalClosedProgramsBindingProof (introduction elimination)
open ID1Completion.InternalStrongInduction (below lift)
open ID1Completion.InternalStrongInductionProof (strongInduction)
open ID1Completion.InternalStrongInductionSyntaxProof (belowRename belowElimSyntax)
open ID1Completion.InternalTagArithmeticSyntaxProof (emb bindEmbedding sucSubst eqnSubst varBind)
open ID1Completion.InternalRecursionClosureSyntaxProof (allBlockSubst liftedEmbedding conjunctionSubst)
open ID1Completion.InternalRawListRecursionSyntaxProof (programSubst)
open ID1Completion.InternalRecursionGraphSyntaxProof (witnessLift liftSubst)
open ID1Completion.InternalSourceIntroductionSyntaxProof (termRelabelAsSubst formulaRelabelAsSubst)
open ID1Completion.InternalAdditionLawsProof (impSubst addSubst)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (boundTerm)
open NumberedWindowInternalLiteralSingletonBoundOpenAboveSentenceProof (boundTermSubst)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionScopeProofV1 (matrixFusionInputsSubst)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeTargetsV1

attribute [local irreducible] programGraph

private theorem columnSubst {α β : Type} (term : Bool) (F G J L : Program 3)
    (raw a b c e af bf cf ef depth li lo ri ro : OTerm α) (ts : α → OTerm β) :
    (interchangeColumn term F G J L raw a b c e af bf cf ef depth li lo ri ro).subst
      (fun x => emb (ts x)) =
    interchangeColumn term F G J L (raw.subst ts) (a.subst ts) (b.subst ts) (c.subst ts) (e.subst ts)
      (af.subst ts) (bf.subst ts) (cf.subst ts) (ef.subst ts) (depth.subst ts)
      (li.subst ts) (lo.subst ts) (ri.subst ts) (ro.subst ts) := by
  cases term <;> simp only [interchangeColumn,matrixPass,matrixColumnReport,Bool.false_eq_true,
    if_false,if_true,impSubst,conjunctionSubst,programSubst,matrixFusionInputsSubst,
    sucSubst,addSubst,eqnSubst]

private theorem boundsSubst {α β : Type} (F G J L : Program 3)
    (a b c e af bf cf ef : OTerm α) (ts : α → OTerm β) :
    (interchangeBound F G J L a b c e af bf cf ef).subst (fun x => emb (ts x)) =
    interchangeBound F G J L (a.subst ts) (b.subst ts) (c.subst ts) (e.subst ts)
      (af.subst ts) (bf.subst ts) (cf.subst ts) (ef.subst ts) := by
  unfold interchangeBound
  rw [allBlockSubst,liftedEmbedding]
  simp only [interchangeBoundBody,columnSubst,boundTermSubst,liftSubst,Term.subst,Sum.elim_inr]

theorem interchangeBoundRename {α β : Type} (F G J L : Program 3)
    (a b c e af bf cf ef : OTerm α) (j : α → β) :
    (interchangeBound F G J L a b c e af bf cf ef).relabel j =
    interchangeBound F G J L (a.relabel j) (b.relabel j) (c.relabel j) (e.relabel j)
      (af.relabel j) (bf.relabel j) (cf.relabel j) (ef.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (interchangeBound F G J L a b c e af bf cf ef).subst (fun x => emb (.var (j x))) = _
  rw [boundsSubst]
  simp only [← termRelabelAsSubst]

theorem interchangeColumnRename {α β : Type} (term : Bool) (F G J L : Program 3)
    (raw a b c e af bf cf ef depth li lo ri ro : OTerm α) (j : α → β) :
    (interchangeColumn term F G J L raw a b c e af bf cf ef depth li lo ri ro).relabel j =
    interchangeColumn term F G J L (raw.relabel j) (a.relabel j) (b.relabel j) (c.relabel j) (e.relabel j)
      (af.relabel j) (bf.relabel j) (cf.relabel j) (ef.relabel j) (depth.relabel j)
      (li.relabel j) (lo.relabel j) (ri.relabel j) (ro.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (interchangeColumn term F G J L raw a b c e af bf cf ef depth li lo ri ro).subst
    (fun x => emb (.var (j x))) = _
  rw [columnSubst]
  simp only [← termRelabelAsSubst]

private theorem clauseSubst {α β : Type} (F G J L : Program 3)
    (raw a b c e af bf cf ef depth li lo ri ro : OTerm α) (ts : α → OTerm β) :
    (interchangeClause F G J L raw a b c e af bf cf ef depth li lo ri ro).subst (fun x => emb (ts x)) =
    interchangeClause F G J L (raw.subst ts) (a.subst ts) (b.subst ts) (c.subst ts) (e.subst ts)
      (af.subst ts) (bf.subst ts) (cf.subst ts) (ef.subst ts) (depth.subst ts)
      (li.subst ts) (lo.subst ts) (ri.subst ts) (ro.subst ts) := by
  simp only [interchangeClause,impSubst,conjunctionSubst,boundsSubst,columnSubst]

private theorem atSubst {α β : Type} (F G J L : Program 3)
    (raw : OTerm α) (ts : α → OTerm β) :
    (interchangeAt F G J L raw).subst (fun x => emb (ts x)) = interchangeAt F G J L (raw.subst ts) := by
  unfold interchangeAt
  rw [allBlockSubst,liftedEmbedding]
  simp only [interchangeBody,clauseSubst,liftSubst,Term.subst,Sum.elim_inr]

private theorem atRename {α β : Type} (F G J L : Program 3)
    (raw : OTerm α) (j : α → β) :
    (interchangeAt F G J L raw).relabel j = interchangeAt F G J L (raw.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (interchangeAt F G J L raw).subst (fun x => emb (.var (j x))) = _
  rw [atSubst]
  simp only [← termRelabelAsSubst]

theorem interchangeBelowRename {α β : Type} (F G J L : Program 3)
    (raw : OTerm α) (j : α → β) :
    (interchangeBelow F G J L raw).relabel j = interchangeBelow F G J L (raw.relabel j) := by
  unfold interchangeBelow
  rw [belowRename]
  unfold interchangePredicate
  rw [atRename]
  rfl

private theorem atInstantiate {α : Type} (F G J L : Program 3) (raw : OTerm α) :
    instantiate (interchangePredicate F G J L) (emb raw) = interchangeAt F G J L raw := by
  rw [interchangePredicate,instantiate,bindEmbedding,atSubst]
  simp only [varBind]

private theorem predicateLift {α : Type} (F G J L : Program 3) :
    lift (interchangePredicate F G J L (α := α)) = interchangePredicate F G J L (α := α ⊕ Fin 1) := by
  unfold lift interchangePredicate
  rw [atRename]
  rfl

private theorem witnessEmb {α : Type} {n : Nat} (v : Fin n → OTerm α) :
    Sum.elim FirstOrder.Language.Term.var (fun i => emb (v i)) =
      (fun x => emb (Sum.elim FirstOrder.Language.Term.var v x)) := by
  funext x
  cases x <;> rfl

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

theorem exact_InterchangeAtIntro (F G J L : Program 3) (raw : OTerm α)
    (use : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (v : Fin 13 → OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (interchangeClause F G J L (raw.relabel j)
        (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11) (v 12))) :
    D B Γ (interchangeAt F G J L raw) := by
  apply introduction B α 13 Γ (interchangeBody F G J L raw)
  exact use (α ⊕ Fin 13) Sum.inl _ (fun i => .var (.inr i))
    (fun f mem => List.mem_map.mpr ⟨f,mem,rfl⟩)

theorem exact_InterchangeAtUse (F G J L : Program 3) (raw : OTerm α) (v : Fin 13 → OTerm α)
    (held : D B Γ (interchangeAt F G J L raw)) :
    D B Γ (interchangeClause F G J L raw
      (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11) (v 12)) := by
  obtain ⟨d⟩ := elimination B α 13 Γ (interchangeBody F G J L raw) (fun i => emb (v i)) held
  rw [witnessEmb v] at d
  simp only [interchangeBody,clauseSubst,witnessLift,Term.subst,Sum.elim_inr] at d
  exact ⟨d⟩

theorem exact_InterchangeEarlier (F G J L : Program 3) (raw child : OTerm α)
    (smaller : D B Γ (ltF child raw)) (earlier : D B Γ (interchangeBelow F G J L raw)) :
    D B Γ (interchangeAt F G J L child) := by
  obtain ⟨allEarlier⟩ := earlier
  obtain ⟨bound⟩ := smaller
  have point := Derivation.universalElimination (emb child) allEarlier
  change Derivation B Γ (instantiate
    ((ltF (.var (.inr 0)) (raw.relabel Sum.inl)).imp (interchangePredicate F G J L)) (emb child)) at point
  rw [belowElimSyntax,atInstantiate] at point
  exact ⟨Derivation.implicationElimination point bound⟩

theorem exact_MatrixInterchangeRawInduction
    (step : ∀ (F G J L : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (raw : OTerm α),
      D B Γ (interchangeBelow F G J L raw) → D B Γ (interchangeAt F G J L raw)) :
    MatrixInterchange := by
  intro F G J L B α Γ raw
  let motive : Formula (α ⊕ Fin 1) := interchangePredicate F G J L
  have next : D B (below (lift motive) (.var (.inr 0)) :: Γ.map weaken) motive := by
    change D B (below (lift (interchangePredicate F G J L (α := α))) (.var (.inr 0)) :: Γ.map weaken)
      (interchangeAt F G J L (.var (.inr 0)))
    rw [predicateLift]
    exact step F G J L B (α ⊕ Fin 1) _ (.var (.inr 0)) ⟨.hypothesis List.mem_cons_self⟩
  obtain ⟨all⟩ := strongInduction motive next
  have point := Derivation.universalElimination (emb raw) all
  change Derivation B Γ (instantiate (interchangePredicate F G J L) (emb raw)) at point
  rw [atInstantiate] at point
  exact ⟨point⟩

theorem exact_InterchangeBoundIntro (F G J L : Program 3) (a b c e af bf cf ef : OTerm α)
    (use : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (v : Fin 7 → OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (interchangeColumn true F G J L (boundTerm (v 0) (v 1))
        (a.relabel j) (b.relabel j) (c.relabel j) (e.relabel j)
        (af.relabel j) (bf.relabel j) (cf.relabel j) (ef.relabel j) (v 2) (v 3) (v 4) (v 5) (v 6))) :
    D B Γ (interchangeBound F G J L a b c e af bf cf ef) := by
  apply introduction B α 7 Γ (interchangeBoundBody F G J L a b c e af bf cf ef)
  exact use (α ⊕ Fin 7) Sum.inl _ (fun i => .var (.inr i))
    (fun f mem => List.mem_map.mpr ⟨f,mem,rfl⟩)

theorem exact_InterchangeBoundUse (F G J L : Program 3) (a b c e af bf cf ef : OTerm α)
    (v : Fin 7 → OTerm α) (held : D B Γ (interchangeBound F G J L a b c e af bf cf ef)) :
    D B Γ (interchangeColumn true F G J L (boundTerm (v 0) (v 1))
      a b c e af bf cf ef (v 2) (v 3) (v 4) (v 5) (v 6)) := by
  obtain ⟨d⟩ := elimination B α 7 Γ (interchangeBoundBody F G J L a b c e af bf cf ef)
    (fun i => emb (v i)) held
  rw [witnessEmb v] at d
  simp only [interchangeBoundBody,columnSubst,boundTermSubst,witnessLift,Term.subst,Sum.elim_inr] at d
  exact ⟨d⟩

#print axioms exact_InterchangeAtIntro
#print axioms exact_InterchangeAtUse
#print axioms exact_InterchangeEarlier
#print axioms exact_MatrixInterchangeRawInduction
#print axioms exact_InterchangeBoundIntro
#print axioms exact_InterchangeBoundUse

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeScopeProofV1
