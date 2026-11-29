module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureInductionTargetsV3
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalStrongInductionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalStrongInductionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsBindingProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionClosureSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSourceIntroductionSyntaxProof

/-! Scope and instantiate the actual argument-measure invariant. Frozen target
SHA-256 `566127c10be8a04d9cc7be07ef7f553911d972292b1e27ef3df2f0a5f0e09ec8`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureInductionScopeProofV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalClosedPrograms (allBlock)
open ID1Completion.InternalClosedProgramsBindingProof (introduction elimination)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalAdditionLawsProof (impSubst)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalRecursionClosureSyntaxProof (allBlockSubst liftedEmbedding conjunctionSubst)
open ID1Completion.InternalRecursionGraphSyntaxProof (witnessLift liftSubst)
open ID1Completion.InternalSourceIntroductionSyntaxProof (formulaRelabelAsSubst termRelabelAsSubst)
open ID1Completion.InternalStrongInduction (below lift)
open ID1Completion.InternalStrongInductionProof (strongInduction)
open ID1Completion.InternalStrongInductionSyntaxProof (belowRename belowElimSyntax)
open ID1Completion.InternalTagArithmeticSyntaxProof (emb bindEmbedding eqn eqnSubst suc sucSubst varBind)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof (unarySubst)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureTargetsV1 (actualArgsMeasure)
open Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureTargetsV3
open Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureInductionTargetsV3

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem parserSubst {β : Type} (out raw : OTerm α) (ts : α → OTerm β) :
    (parserGraph out raw).subst (fun a => emb (ts a)) = parserGraph (out.subst ts) (raw.subst ts) := by
  change (unary parser out raw).subst _ = unary parser (out.subst ts) (raw.subst ts)
  exact unarySubst parser out raw ts

private theorem lawSubst {β : Type} (F : Program 1) (raw : OTerm α) (v : Fin 3 → OTerm α) (ts : α → OTerm β) :
    (measureLaw F raw v).subst (fun a => emb (ts a)) =
      measureLaw F (raw.subst ts) (fun i => (v i).subst ts) := by
  simp only [measureLaw,measureFields,impSubst,conjunctionSubst,eqnSubst,parserSubst,sucSubst,unarySubst]

private theorem atSubst {β : Type} (F : Program 1) (raw : OTerm α) (ts : α → OTerm β) :
    (measureAt F raw).subst (fun a => emb (ts a)) = measureAt F (raw.subst ts) := by
  unfold measureAt measureBody
  rw [allBlockSubst,liftedEmbedding,lawSubst]
  simp only [liftSubst,FirstOrder.Language.Term.subst,Sum.elim_inr]

private theorem atRename {β : Type} (F : Program 1) (raw : OTerm α) (j : α → β) :
    (measureAt F raw).relabel j = measureAt F (raw.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (measureAt F raw).subst (fun a => emb (.var (j a))) = _
  rw [atSubst]
  simp only [← termRelabelAsSubst]

theorem measureBelowRename {β : Type} (F : Program 1) (raw : OTerm α) (j : α → β) :
    (measureBelow F raw).relabel j = measureBelow F (raw.relabel j) := by
  unfold measureBelow
  rw [belowRename]
  unfold measurePredicate
  rw [atRename]
  rfl

private theorem instantiateAt (F : Program 1) (raw : OTerm α) :
    instantiate (measurePredicate F) (emb raw) = measureAt F raw := by
  rw [measurePredicate,instantiate,bindEmbedding,atSubst]
  simp only [varBind]

private theorem predicateLift (F : Program 1) :
    lift (measurePredicate F (α := α)) = measurePredicate F (α := α ⊕ Fin 1) := by
  unfold lift measurePredicate
  rw [atRename]
  rfl

private theorem witness (F : Program 1) (raw : OTerm α) (v : Fin 3 → OTerm α) :
    (measureBody F raw).subst (Sum.elim FirstOrder.Language.Term.var (fun i => emb (v i))) =
      measureLaw F raw v := by
  have tape : Sum.elim FirstOrder.Language.Term.var (fun i => emb (v i)) =
      (fun a => emb (Sum.elim FirstOrder.Language.Term.var v a)) := by
    funext a
    cases a <;> rfl
  rw [tape]
  simp only [measureBody,lawSubst,witnessLift,FirstOrder.Language.Term.subst,Sum.elim_inr]

private theorem applyAt (F : Program 1) (raw scratch actual dense : OTerm α)
    (held : D B Γ (measureAt F raw))
    (parsed : D B Γ (parserGraph (suc scratch) raw))
    (sparse : D B Γ (unary (actualArgsMeasure F) actual raw))
    (packed : D B Γ (unary (denseArgsMeasure F) dense scratch)) : D B Γ (eqn actual dense) := by
  let v : Fin 3 → OTerm α := ![scratch,actual,dense]
  obtain ⟨law⟩ := elimination B α 3 Γ (measureBody F raw) (fun i => emb (v i)) held
  rw [witness] at law
  obtain ⟨p⟩ := parsed
  obtain ⟨q⟩ := sparse
  obtain ⟨r⟩ := packed
  exact ⟨.implicationElimination law (.conjunctionIntroduction p (.conjunctionIntroduction q r))⟩

theorem exact_SmallerDenseArgsMeasure (F : Program 1) (raw key scratch actual dense : OTerm α)
    (prior : D B Γ (measureBelow F key))
    (smaller : D B Γ (ltF raw key))
    (parsed : D B Γ (parserGraph (suc scratch) raw))
    (sparse : D B Γ (unary (actualArgsMeasure F) actual raw))
    (packed : D B Γ (unary (denseArgsMeasure F) dense scratch)) : D B Γ (eqn actual dense) := by
  obtain ⟨all⟩ := prior
  obtain ⟨low⟩ := smaller
  have next := Derivation.universalElimination (emb raw) all
  change Derivation B Γ (instantiate
    ((ltF (.var (.inr 0)) (key.relabel Sum.inl)).imp (measurePredicate F)) (emb raw)) at next
  rw [belowElimSyntax,instantiateAt] at next
  exact applyAt F raw scratch actual dense ⟨.implicationElimination next low⟩ parsed sparse packed

private theorem block (F : Program 1) (raw : OTerm α)
    (step : DenseArgsMeasureStep) (earlier : D B Γ (measureBelow F raw)) : D B Γ (measureAt F raw) := by
  let j : α → α ⊕ Fin 3 := Sum.inl
  let v : Fin 3 → OTerm (α ⊕ Fin 3) := fun i => .var (.inr i)
  let held := measureFields F (raw.relabel j) v
  let Δ := held :: Γ.map (fun q => q.relabel j)
  apply introduction B α 3 Γ (measureBody F raw)
  have keep : ∀ p ∈ Γ, p.relabel j ∈ Δ :=
    fun p h => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p,h,rfl⟩)
  have prev := renameInto earlier j Δ keep
  rw [measureBelowRename] at prev
  have data : Derivation B Δ held := .hypothesis List.mem_cons_self
  obtain ⟨done⟩ := step F B (α ⊕ Fin 3) Δ (raw.relabel j) (v 0) (v 1) (v 2) prev
    ⟨.conjunctionLeft data⟩ ⟨.conjunctionLeft (.conjunctionRight data)⟩
    ⟨.conjunctionRight (.conjunctionRight data)⟩
  exact ⟨.implicationIntroduction done⟩

theorem exact_DenseArgsMeasureInduction (step : DenseArgsMeasureStep) : OpenActualDenseArgsMeasure := by
  intro F B α Γ raw scratch actual dense parsed sparse packed
  let motive := measurePredicate F (α := α)
  let key : OTerm (α ⊕ Fin 1) := .var (.inr 0)
  have localStep : D B (below (lift motive) key :: Γ.map weaken) motive := by
    change D B (below (lift (measurePredicate F (α := α))) key :: Γ.map weaken) (measureAt F key)
    rw [predicateLift]
    exact block F key step ⟨.hypothesis List.mem_cons_self⟩
  obtain ⟨all⟩ := strongInduction motive localStep
  have here := Derivation.universalElimination (emb raw) all
  change Derivation B Γ (instantiate (measurePredicate F) (emb raw)) at here
  rw [instantiateAt] at here
  exact applyAt F raw scratch actual dense ⟨here⟩ parsed sparse packed

#print axioms exact_SmallerDenseArgsMeasure
#print axioms exact_DenseArgsMeasureInduction

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureInductionScopeProofV2
