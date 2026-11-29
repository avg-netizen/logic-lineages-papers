module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeIndexedScratchMapTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSourceIntroductionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

/-! Frozen target SHA-256 `1576af7fa7ff2b6e84447d9e6553ac46d76116033ed97b8c3ab084fa58a1b430`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeIndexedScratchMapScopeProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAdditionLawsProof (impSubst liftNext varNext)
open ID1Completion.InternalClosedPrograms (allBlock)
open ID1Completion.InternalClosedProgramsBindingProof (actualFiniteUniversalIntroduction actualFiniteUniversalElimination)
open ID1Completion.InternalControlGraphSupportProof (valueUnique outputTransport)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalRawListRecursion (drop)
open ID1Completion.InternalRawListRecursionSupportProof (dropZero)
open ID1Completion.InternalRawListRecursionSyntaxProof (dropGraph programSubst consTermSubst emptySubst)
open ID1Completion.InternalRecursionClosureSyntaxProof (conjunctionSubst allBlockSubst liftedEmbedding)
open ID1Completion.InternalRecursionGraphSyntaxProof (witnessLift liftSubst)
open ID1Completion.InternalSourceIntroductionSyntaxProof (formulaRelabelAsSubst termRelabelAsSubst)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm natInduction)
open ID1Completion.InternalTagArithmeticSyntaxProof
  (emb z suc zSubst sucSubst zRelabel sucRelabel bindEmbedding liftBind varBind nextEmbedding)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapTargetsV1 (scratchMap)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneSharedExchangeIndexedScratchMapTargetsV1
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andL andR hyp impI mp)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α β : Type} {Γ : List (Formula α)}

private theorem threeSubst (x y z : OTerm α) (ts : α → OTerm β) :
    (fun i : Fin 3 => ((![x,y,z] : Fin 3 → OTerm α) i).subst ts) =
      ![x.subst ts,y.subst ts,z.subst ts] := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j))) i

private theorem factsSubst (F : Program 3) (a d i l r tail target : OTerm α) (ts : α → OTerm β) :
    (indexedMapFacts F a d i l r tail target).subst (fun n => emb (ts n)) =
      indexedMapFacts F (a.subst ts) (d.subst ts) (i.subst ts) (l.subst ts) (r.subst ts)
        (tail.subst ts) (target.subst ts) := by
  simp only [indexedMapFacts,conjunctionSubst,dropGraph,programSubst,threeSubst,consTermSubst,emptySubst,sucSubst]

private theorem conclusionSubst (F : Program 3) (a d tail target : OTerm α) (ts : α → OTerm β) :
    (indexedMapConclusion F a d tail target).subst (fun n => emb (ts n)) =
      indexedMapConclusion F (a.subst ts) (d.subst ts) (tail.subst ts) (target.subst ts) := by
  simp only [indexedMapConclusion,programSubst,threeSubst,sucSubst]

private theorem rowsSubst (F : Program 3) (a d i : OTerm α) (ts : α → OTerm β) :
    (indexedMapsAt F a d i).subst (fun n => emb (ts n)) =
      indexedMapsAt F (a.subst ts) (d.subst ts) (i.subst ts) := by
  unfold indexedMapsAt indexedMapBody
  rw [allBlockSubst,liftedEmbedding,impSubst,factsSubst,conclusionSubst]
  simp only [liftSubst,Term.subst,Sum.elim_inr]

theorem indexedMapFactsRename (F : Program 3) (a d i l r tail target : OTerm α) (j : α → β) :
    (indexedMapFacts F a d i l r tail target).relabel j =
      indexedMapFacts F (a.relabel j) (d.relabel j) (i.relabel j) (l.relabel j) (r.relabel j)
        (tail.relabel j) (target.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (indexedMapFacts F a d i l r tail target).subst (fun n => emb (.var (j n))) = _
  rw [factsSubst]
  simp only [← termRelabelAsSubst]

theorem indexedMapConclusionRename (F : Program 3) (a d tail target : OTerm α) (j : α → β) :
    (indexedMapConclusion F a d tail target).relabel j =
      indexedMapConclusion F (a.relabel j) (d.relabel j) (tail.relabel j) (target.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (indexedMapConclusion F a d tail target).subst (fun n => emb (.var (j n))) = _
  rw [conclusionSubst]
  simp only [← termRelabelAsSubst]

theorem indexedMapsAtRename (F : Program 3) (a d i : OTerm α) (j : α → β) :
    (indexedMapsAt F a d i).relabel j = indexedMapsAt F (a.relabel j) (d.relabel j) (i.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (indexedMapsAt F a d i).subst (fun n => emb (.var (j n))) = _
  rw [rowsSubst]
  simp only [← termRelabelAsSubst]

private theorem bodyWitness (F : Program 3) (a d i : OTerm α) (v : Fin 4 → OTerm α) :
    (indexedMapBody F a d i).subst (Sum.elim FirstOrder.Language.Term.var (fun k => emb (v k))) =
      (indexedMapFacts F a d i (v 0) (v 1) (v 2) (v 3)).imp
        (indexedMapConclusion F a d (v 2) (v 3)) := by
  have tape : Sum.elim FirstOrder.Language.Term.var (fun k => emb (v k)) =
      (fun n => emb (Sum.elim FirstOrder.Language.Term.var v n)) := by
    funext n
    cases n <;> rfl
  rw [tape]
  simp only [indexedMapBody,impSubst,factsSubst,conclusionSubst,witnessLift,Term.subst,Sum.elim_inr]

theorem exact_ApplyIndexedMapsAt (F : Program 3) (a d i l r tail target : OTerm α)
    (held : D B Γ (indexedMapsAt F a d i))
    (facts : D B Γ (indexedMapFacts F a d i l r tail target)) :
    D B Γ (indexedMapConclusion F a d tail target) := by
  let v : Fin 4 → OTerm α := ![l,r,tail,target]
  obtain ⟨result⟩ := actualFiniteUniversalElimination B α 4 Γ (indexedMapBody F a d i) (fun k => emb (v k)) held
  rw [bodyWitness F a d i v] at result
  exact mp ⟨result⟩ facts

private theorem atZero (F : Program 3) (a d l r tail target : OTerm α)
    (facts : D B Γ (indexedMapFacts F a d z l r tail target)) :
    D B Γ (indexedMapConclusion F a d tail target) := by
  have shared : D B Γ (dropGraph (suc tail) z l) := andL (andR facts)
  have other : D B Γ (dropGraph target z r) := andR (andR facts)
  have source := valueUnique drop l (suc tail) ![z,l] (dropZero l) shared
  have targetEq := valueUnique drop r target ![z,r] (dropZero r) other
  have moved : D B Γ (programGraph (scratchMap F) r ![suc tail,a,d]) := by
    apply inputsTransport (scratchMap F) r ![l,a,d] ![suc tail,a,d] _ (andL facts)
    intro j
    exact Fin.cases source (fun _ => ⟨refl _⟩) j
  exact outputTransport (scratchMap F) r target ![suc tail,a,d] targetEq moved

private theorem rowFrom (F : Program 3) (a d i : OTerm α)
    (make : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (l r tail target : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      D B Δ (indexedMapFacts F (a.relabel j) (d.relabel j) (i.relabel j) l r tail target) →
      D B Δ (indexedMapConclusion F (a.relabel j) (d.relabel j) tail target)) :
    D B Γ (indexedMapsAt F a d i) := by
  let j : α → α ⊕ Fin 4 := Sum.inl
  let v : Fin 4 → OTerm (α ⊕ Fin 4) := fun k => .var (.inr k)
  let own := indexedMapFacts F (a.relabel j) (d.relabel j) (i.relabel j) (v 0) (v 1) (v 2) (v 3)
  let Δ := own :: Γ.map (fun p => p.relabel j)
  have keep (p : Formula α) (h : p ∈ Γ) : p.relabel j ∈ Δ :=
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p,h,rfl⟩)
  apply actualFiniteUniversalIntroduction B α 4 Γ (indexedMapBody F a d i)
  exact impI (make _ j Δ (v 0) (v 1) (v 2) (v 3) keep hyp)

theorem exact_OpenIndexedScratchMapSuffixFromStep (step : IndexedScratchMapStep) : OpenIndexedScratchMapSuffix := by
  intro F B α Γ arg depth index source mapped tail target facts
  let j : α → α ⊕ Fin 1 := Sum.inl
  let a := arg.relabel j
  let d := depth.relabel j
  let n : OTerm (α ⊕ Fin 1) := .var (.inr 0)
  let motive := indexedMapsAt F a d n
  have baseAll : D B Γ (indexedMapsAt F arg depth z) := by
    apply rowFrom
    intro β k Δ l r p q _ actual
    rw [zRelabel] at actual
    exact atZero F (arg.relabel k) (depth.relabel k) l r p q actual
  have instantiateAt (idx : OTerm α) : instantiate motive (emb idx) = indexedMapsAt F arg depth idx := by
    simp only [motive,a,d,n,j,instantiate,bindEmbedding,rowsSubst,liftBind,varBind]
  have next : successorInstance motive = indexedMapsAt F a d (suc n) := by
    simp only [motive,a,d,n,j,successorInstance,nextEmbedding,rowsSubst,liftNext,varNext]
  have base : D B Γ (instantiate motive (emb z)) := (instantiateAt z).symm ▸ baseAll
  have successor : D B (motive :: Γ.map weaken) (successorInstance motive) := by
    rw [next]
    apply rowFrom
    intro β k Δ l r p q keep actual
    have earlier : D B Δ (indexedMapsAt F (a.relabel k) (d.relabel k) (n.relabel k)) := by
      have held : D B (motive :: Γ.map weaken) motive := hyp
      have renamed := renameInto held k Δ keep
      change D B Δ ((indexedMapsAt F a d n).relabel k) at renamed
      rw [indexedMapsAtRename] at renamed
      exact renamed
    rw [sucRelabel] at actual
    exact step F B β Δ (a.relabel k) (d.relabel k) (n.relabel k) l r p q earlier actual
  obtain ⟨first⟩ := base
  obtain ⟨further⟩ := successor
  have here := Derivation.universalElimination (emb index) (natInduction motive first further)
  rw [instantiateAt index] at here
  exact exact_ApplyIndexedMapsAt F arg depth index source mapped tail target ⟨here⟩ facts

#print axioms indexedMapFactsRename
#print axioms indexedMapConclusionRename
#print axioms indexedMapsAtRename
#print axioms exact_ApplyIndexedMapsAt
#print axioms exact_OpenIndexedScratchMapSuffixFromStep

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeIndexedScratchMapScopeProofV1
