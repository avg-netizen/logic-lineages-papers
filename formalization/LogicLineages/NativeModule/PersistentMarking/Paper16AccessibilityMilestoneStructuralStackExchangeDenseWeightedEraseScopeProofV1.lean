module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseWeightedEraseTargetsV1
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

/-! Scope and instantiate the actual dense weighted erasure invariant.
Frozen target SHA-256 `d67f700679e673c3376ddee3d1ae8edbe1f545ce3cf735a8e40e2f1f1f714e83`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseWeightedEraseScopeProofV1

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
open ID1Completion.InternalTagArithmeticSyntaxProof (emb bindEmbedding suc z sucSubst zSubst varBind)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralScratchErase (state)
open NumberedWindowInternalChosenAuxMeasureCombineOpenTargets (codePair)
open ID1Completion.InternalRawListRecursionSyntaxProof (programSubst)
open NumberedWindowInternalSparseRawRunShapeMotiveProof (pairSubst)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof (unarySubst)
open Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureTargetsV3
open Paper16AccessibilityMilestoneStructuralStackExchangeDenseWeightedEraseTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem lawSubst {β : Type} (F : Program 1) (raw : OTerm α) (v : Fin 6 → OTerm α) (ts : α → OTerm β) :
    (eraseLaw F raw v).subst (fun a => emb (ts a)) =
      eraseLaw F (raw.subst ts) (fun i => (v i).subst ts) := by
  simp only [eraseLaw,eraseFields,impSubst,conjunctionSubst,codePair,programSubst,pairSubst,sucSubst,zSubst,unarySubst]

private theorem atSubst {β : Type} (F : Program 1) (raw : OTerm α) (ts : α → OTerm β) :
    (eraseAt F raw).subst (fun a => emb (ts a)) = eraseAt F (raw.subst ts) := by
  unfold eraseAt eraseBody
  rw [allBlockSubst,liftedEmbedding,lawSubst]
  simp only [liftSubst,FirstOrder.Language.Term.subst,Sum.elim_inr]

private theorem atRename {β : Type} (F : Program 1) (raw : OTerm α) (j : α → β) :
    (eraseAt F raw).relabel j = eraseAt F (raw.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (eraseAt F raw).subst (fun a => emb (.var (j a))) = _
  rw [atSubst]
  simp only [← termRelabelAsSubst]

theorem eraseBelowRename {β : Type} (F : Program 1) (raw : OTerm α) (j : α → β) :
    (eraseBelow F raw).relabel j = eraseBelow F (raw.relabel j) := by
  unfold eraseBelow
  rw [belowRename]
  unfold eraseMotive
  rw [atRename]
  rfl

private theorem instantiateAt (F : Program 1) (raw : OTerm α) :
    instantiate (eraseMotive F) (emb raw) = eraseAt F raw := by
  rw [eraseMotive,instantiate,bindEmbedding,atSubst]
  simp only [varBind]

private theorem predicateLift (F : Program 1) :
    lift (eraseMotive F (α := α)) = eraseMotive F (α := α ⊕ Fin 1) := by
  unfold lift eraseMotive
  rw [atRename]
  rfl

private theorem witness (F : Program 1) (raw : OTerm α) (v : Fin 6 → OTerm α) :
    (eraseBody F raw).subst (Sum.elim FirstOrder.Language.Term.var (fun i => emb (v i))) =
      eraseLaw F raw v := by
  have tape : Sum.elim FirstOrder.Language.Term.var (fun i => emb (v i)) =
      (fun a => emb (Sum.elim FirstOrder.Language.Term.var v a)) := by
    funext a
    cases a <;> rfl
  rw [tape]
  simp only [eraseBody,lawSubst,witnessLift,FirstOrder.Language.Term.subst,Sum.elim_inr]

private theorem applyAt (weight : Program 1) (raw needle acc rest total remaining w : OTerm α)
    (held : D B Γ (eraseAt weight raw))
    (run : D B Γ (programGraph state acc ![raw,needle]))
    (pair : D B Γ (codePair acc (suc z) rest))
    (sum : D B Γ (unary (denseArgumentFold weight) total raw))
    (tail : D B Γ (unary (denseArgumentFold weight) remaining rest))
    (key : D B Γ (unary weight w needle)) :
    D B Γ (programGraph denseMeasureMerge total ![w,remaining]) := by
  let v : Fin 6 → OTerm α := ![needle,acc,rest,total,remaining,w]
  obtain ⟨law⟩ := elimination B α 6 Γ (eraseBody weight raw) (fun i => emb (v i)) held
  rw [witness] at law
  obtain ⟨p⟩ := run
  obtain ⟨q⟩ := pair
  obtain ⟨r⟩ := sum
  obtain ⟨t⟩ := tail
  obtain ⟨u⟩ := key
  exact ⟨.implicationElimination law (.conjunctionIntroduction p (.conjunctionIntroduction q
    (.conjunctionIntroduction r (.conjunctionIntroduction t u))))⟩

theorem exact_SmallerDenseWeightedErase (weight : Program 1)
    (raw rank needle acc rest total remaining w : OTerm α)
    (prior : D B Γ (eraseBelow weight rank)) (smaller : D B Γ (ltF raw rank))
    (run : D B Γ (programGraph state acc ![raw,needle]))
    (pair : D B Γ (codePair acc (suc z) rest))
    (sum : D B Γ (unary (denseArgumentFold weight) total raw))
    (tail : D B Γ (unary (denseArgumentFold weight) remaining rest))
    (key : D B Γ (unary weight w needle)) :
    D B Γ (programGraph denseMeasureMerge total ![w,remaining]) := by
  obtain ⟨all⟩ := prior
  obtain ⟨low⟩ := smaller
  have next := Derivation.universalElimination (emb raw) all
  change Derivation B Γ (instantiate
    ((ltF (.var (.inr 0)) (rank.relabel Sum.inl)).imp (eraseMotive weight)) (emb raw)) at next
  rw [belowElimSyntax,instantiateAt] at next
  exact applyAt weight raw needle acc rest total remaining w
    ⟨.implicationElimination next low⟩ run pair sum tail key

private theorem block (weight : Program 1) (raw : OTerm α)
    (step : DenseWeightedEraseStep) (earlier : D B Γ (eraseBelow weight raw)) :
    D B Γ (eraseAt weight raw) := by
  let j : α → α ⊕ Fin 6 := Sum.inl
  let v : Fin 6 → OTerm (α ⊕ Fin 6) := fun i => .var (.inr i)
  let held := eraseFields weight (raw.relabel j) v
  let Δ := held :: Γ.map (fun q => q.relabel j)
  apply introduction B α 6 Γ (eraseBody weight raw)
  have keep : ∀ p ∈ Γ, p.relabel j ∈ Δ :=
    fun p hp => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p,hp,rfl⟩)
  have prev := renameInto earlier j Δ keep
  rw [eraseBelowRename] at prev
  have data : Derivation B Δ held := .hypothesis List.mem_cons_self
  have p := Derivation.conjunctionRight data
  have q := Derivation.conjunctionRight p
  have r := Derivation.conjunctionRight q
  obtain ⟨done⟩ := step weight B (α ⊕ Fin 6) Δ (raw.relabel j)
    (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) prev
    ⟨.conjunctionLeft data⟩ ⟨.conjunctionLeft p⟩ ⟨.conjunctionLeft q⟩
    ⟨.conjunctionLeft r⟩ ⟨.conjunctionRight r⟩
  exact ⟨.implicationIntroduction done⟩

theorem exact_DenseWeightedEraseInduction (step : DenseWeightedEraseStep) : OpenDenseWeightedErase := by
  intro weight B α Γ raw needle acc rest total remaining w run pair sum tail key
  let motive := eraseMotive weight (α := α)
  let atZero : OTerm (α ⊕ Fin 1) := .var (.inr 0)
  have localStep : D B (below (lift motive) atZero :: Γ.map weaken) motive := by
    change D B (below (lift (eraseMotive weight (α := α))) atZero :: Γ.map weaken) (eraseAt weight atZero)
    rw [predicateLift]
    exact block weight atZero step ⟨.hypothesis List.mem_cons_self⟩
  obtain ⟨all⟩ := strongInduction motive localStep
  have here := Derivation.universalElimination (emb raw) all
  change Derivation B Γ (instantiate (eraseMotive weight) (emb raw)) at here
  rw [instantiateAt] at here
  exact applyAt weight raw needle acc rest total remaining w ⟨here⟩ run pair sum tail key

#print axioms exact_SmallerDenseWeightedErase
#print axioms exact_DenseWeightedEraseInduction

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseWeightedEraseScopeProofV1
