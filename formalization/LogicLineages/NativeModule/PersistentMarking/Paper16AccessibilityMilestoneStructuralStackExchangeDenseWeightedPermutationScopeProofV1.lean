module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseWeightedPermutationTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawRunShapeMotiveProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalStrongInductionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalStrongInductionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsBindingProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionClosureSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSourceIntroductionSyntaxProof

/-! Scope and instantiate the actual dense weighted permutation invariant.
Frozen target SHA-256 `4f1d3cadf9fd7298d96a3e40bac8c47b99598ccc91b788813e52aa54271fd5b9`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseWeightedPermutationScopeProofV1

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
open ID1Completion.InternalTagArithmeticSyntaxProof (emb bindEmbedding eqn eqnSubst suc sucSubst z zSubst varBind)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralCount (permutation)
open ID1Completion.InternalRawListRecursionSyntaxProof (programSubst)
open NumberedWindowInternalSparseRawRunShapeMotiveProof (pairSubst)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof (unarySubst)
open Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureTargetsV3
open Paper16AccessibilityMilestoneStructuralStackExchangeDenseWeightedPermutationTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem lawSubst {β : Type} (F : Program 1) (raw : OTerm α) (v : Fin 3 → OTerm α) (ts : α → OTerm β) :
    (weightedPermLaw F raw v).subst (fun a => emb (ts a)) =
      weightedPermLaw F (raw.subst ts) (fun i => (v i).subst ts) := by
  simp only [weightedPermLaw,weightedPermFields,impSubst,conjunctionSubst,eqnSubst,programSubst,pairSubst,sucSubst,zSubst,unarySubst]

private theorem atSubst {β : Type} (F : Program 1) (raw : OTerm α) (ts : α → OTerm β) :
    (weightedPermAt F raw).subst (fun a => emb (ts a)) = weightedPermAt F (raw.subst ts) := by
  unfold weightedPermAt weightedPermBody
  rw [allBlockSubst,liftedEmbedding,lawSubst]
  simp only [liftSubst,FirstOrder.Language.Term.subst,Sum.elim_inr]

private theorem atRename {β : Type} (F : Program 1) (raw : OTerm α) (j : α → β) :
    (weightedPermAt F raw).relabel j = weightedPermAt F (raw.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (weightedPermAt F raw).subst (fun a => emb (.var (j a))) = _
  rw [atSubst]
  simp only [← termRelabelAsSubst]

theorem weightedPermBelowRename {β : Type} (F : Program 1) (raw : OTerm α) (j : α → β) :
    (weightedPermBelow F raw).relabel j = weightedPermBelow F (raw.relabel j) := by
  unfold weightedPermBelow
  rw [belowRename]
  unfold weightedPermMotive
  rw [atRename]
  rfl

private theorem instantiateAt (F : Program 1) (raw : OTerm α) :
    instantiate (weightedPermMotive F) (emb raw) = weightedPermAt F raw := by
  rw [weightedPermMotive,instantiate,bindEmbedding,atSubst]
  simp only [varBind]

private theorem predicateLift (F : Program 1) :
    lift (weightedPermMotive F (α := α)) = weightedPermMotive F (α := α ⊕ Fin 1) := by
  unfold lift weightedPermMotive
  rw [atRename]
  rfl

private theorem witness (F : Program 1) (raw : OTerm α) (v : Fin 3 → OTerm α) :
    (weightedPermBody F raw).subst (Sum.elim FirstOrder.Language.Term.var (fun i => emb (v i))) =
      weightedPermLaw F raw v := by
  have tape : Sum.elim FirstOrder.Language.Term.var (fun i => emb (v i)) =
      (fun a => emb (Sum.elim FirstOrder.Language.Term.var v a)) := by
    funext a
    cases a <;> rfl
  rw [tape]
  simp only [weightedPermBody,lawSubst,witnessLift,FirstOrder.Language.Term.subst,Sum.elim_inr]

private theorem applyAt (F : Program 1) (raw scratch actual dense : OTerm α)
    (held : D B Γ (weightedPermAt F raw))
    (parsed : D B Γ (programGraph permutation (suc z) ![raw,scratch]))
    (sparse : D B Γ (unary (denseArgumentFold F) actual raw))
    (packed : D B Γ (unary (denseArgumentFold F) dense scratch)) : D B Γ (eqn actual dense) := by
  let v : Fin 3 → OTerm α := ![scratch,actual,dense]
  obtain ⟨law⟩ := elimination B α 3 Γ (weightedPermBody F raw) (fun i => emb (v i)) held
  rw [witness] at law
  obtain ⟨p⟩ := parsed
  obtain ⟨q⟩ := sparse
  obtain ⟨r⟩ := packed
  exact ⟨.implicationElimination law (.conjunctionIntroduction p (.conjunctionIntroduction q r))⟩

theorem exact_SmallerWeightedPermutation (F : Program 1) (raw key scratch actual dense : OTerm α)
    (prior : D B Γ (weightedPermBelow F key))
    (smaller : D B Γ (ltF raw key))
    (parsed : D B Γ (programGraph permutation (suc z) ![raw,scratch]))
    (sparse : D B Γ (unary (denseArgumentFold F) actual raw))
    (packed : D B Γ (unary (denseArgumentFold F) dense scratch)) : D B Γ (eqn actual dense) := by
  obtain ⟨all⟩ := prior
  obtain ⟨low⟩ := smaller
  have next := Derivation.universalElimination (emb raw) all
  change Derivation B Γ (instantiate
    ((ltF (.var (.inr 0)) (key.relabel Sum.inl)).imp (weightedPermMotive F)) (emb raw)) at next
  rw [belowElimSyntax,instantiateAt] at next
  exact applyAt F raw scratch actual dense ⟨.implicationElimination next low⟩ parsed sparse packed

private theorem block (F : Program 1) (raw : OTerm α)
    (step : DenseWeightedPermutationStep) (earlier : D B Γ (weightedPermBelow F raw)) : D B Γ (weightedPermAt F raw) := by
  let j : α → α ⊕ Fin 3 := Sum.inl
  let v : Fin 3 → OTerm (α ⊕ Fin 3) := fun i => .var (.inr i)
  let held := weightedPermFields F (raw.relabel j) v
  let Δ := held :: Γ.map (fun q => q.relabel j)
  apply introduction B α 3 Γ (weightedPermBody F raw)
  have keep : ∀ p ∈ Γ, p.relabel j ∈ Δ :=
    fun p h => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p,h,rfl⟩)
  have prev := renameInto earlier j Δ keep
  rw [weightedPermBelowRename] at prev
  have data : Derivation B Δ held := .hypothesis List.mem_cons_self
  obtain ⟨done⟩ := step F B (α ⊕ Fin 3) Δ (raw.relabel j) (v 0) (v 1) (v 2) prev
    ⟨.conjunctionLeft data⟩ ⟨.conjunctionLeft (.conjunctionRight data)⟩
    ⟨.conjunctionRight (.conjunctionRight data)⟩
  exact ⟨.implicationIntroduction done⟩

theorem exact_DenseWeightedPermutationInduction (step : DenseWeightedPermutationStep) : OpenDenseWeightedPermutation := by
  intro F B α Γ raw scratch actual dense parsed sparse packed
  let motive := weightedPermMotive F (α := α)
  let key : OTerm (α ⊕ Fin 1) := .var (.inr 0)
  have localStep : D B (below (lift motive) key :: Γ.map weaken) motive := by
    change D B (below (lift (weightedPermMotive F (α := α))) key :: Γ.map weaken) (weightedPermAt F key)
    rw [predicateLift]
    exact block F key step ⟨.hypothesis List.mem_cons_self⟩
  obtain ⟨all⟩ := strongInduction motive localStep
  have here := Derivation.universalElimination (emb raw) all
  change Derivation B Γ (instantiate (weightedPermMotive F) (emb raw)) at here
  rw [instantiateAt] at here
  exact applyAt F raw scratch actual dense ⟨here⟩ parsed sparse packed

#print axioms exact_SmallerWeightedPermutation
#print axioms exact_DenseWeightedPermutationInduction

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseWeightedPermutationScopeProofV1
