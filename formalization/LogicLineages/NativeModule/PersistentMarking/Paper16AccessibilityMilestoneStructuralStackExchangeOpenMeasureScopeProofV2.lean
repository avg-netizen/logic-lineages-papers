module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureTargetsV2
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

/-! Same-pair-rank induction for both physical structural measure columns.
Frozen target SHA-256 `7457acde3260c09bdb9cbd9ce77e1a3c0a1860487f93a978d173ca9734aec4a6`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureScopeProofV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open Paper16AccessibilityMilestoneStructuralStackExchangeInductionTargetsV1 (ExchangeImagePrograms imageSyntax imageExchange)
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
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureTargetsV2

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem lawSubst {β : Type} (P : ExchangeImagePrograms) (F : Program 1) (terms : Bool)
    (key : OTerm α) (v : Fin 4 → OTerm α) (ts : α → OTerm β) :
    (exchangeMeasureLaw P F terms key v).subst (fun a => emb (ts a)) =
      exchangeMeasureLaw P F terms (key.subst ts) (fun i => (v i).subst ts) := by
  simp only [exchangeMeasureLaw, exchangeMeasureFields, impSubst, conjunctionSubst,
    ID1Completion.InternalTagArithmeticSyntaxProof.eqnSubst, pairTerm, addSubst, mulSubst,
    unarySubst, programSubst, pairSubst, sucSubst, zSubst]

private theorem bodySubst {β : Type} (P : ExchangeImagePrograms) (F : Program 1) (terms : Bool)
    (key : OTerm α) (ts : α → OTerm β) :
    (ID1Completion.InternalClosedPrograms.allBlock (exchangeMeasureBody P F terms key)).subst (fun a => emb (ts a)) =
      ID1Completion.InternalClosedPrograms.allBlock (exchangeMeasureBody P F terms (key.subst ts)) := by
  unfold exchangeMeasureBody
  rw [allBlockSubst, liftedEmbedding, lawSubst]
  simp only [liftSubst, FirstOrder.Language.Term.subst, Sum.elim_inr]

private theorem atSubst {β : Type} (P : ExchangeImagePrograms) (F : Program 1) (key : OTerm α) (ts : α → OTerm β) :
    (exchangeMeasureAt P F key).subst (fun a => emb (ts a)) = exchangeMeasureAt P F (key.subst ts) := by
  simp only [exchangeMeasureAt, conjunctionSubst, bodySubst]

private theorem atRename {β : Type} (P : ExchangeImagePrograms) (F : Program 1) (key : OTerm α) (j : α → β) :
    (exchangeMeasureAt P F key).relabel j = exchangeMeasureAt P F (key.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (exchangeMeasureAt P F key).subst (fun a => emb (.var (j a))) = _
  rw [atSubst]
  simp only [← termRelabelAsSubst]

theorem exchangeMeasureBelowRename {β : Type} (P : ExchangeImagePrograms) (F : Program 1) (key : OTerm α) (j : α → β) :
    (exchangeMeasureBelow P F key).relabel j = exchangeMeasureBelow P F (key.relabel j) := by
  unfold exchangeMeasureBelow
  rw [belowRename]
  unfold exchangeMeasurePredicate
  rw [atRename]
  rfl

private theorem instantiateAt (P : ExchangeImagePrograms) (F : Program 1) (key : OTerm α) :
    instantiate (exchangeMeasurePredicate P F) (emb key) = exchangeMeasureAt P F key := by
  rw [exchangeMeasurePredicate, instantiate, bindEmbedding, atSubst]
  simp only [varBind]

private theorem predicateLift (P : ExchangeImagePrograms) (F : Program 1) :
    lift (exchangeMeasurePredicate P F (α := α)) = exchangeMeasurePredicate P F (α := α ⊕ Fin 1) := by
  unfold lift exchangeMeasurePredicate
  rw [atRename]
  rfl

theorem exchangeMeasureMoveBelow (P : ExchangeImagePrograms) (F : Program 1) (old new : OTerm α)
    (same : D B Γ (eqn old new)) (earlier : D B Γ (exchangeMeasureBelow P F old)) :
    D B Γ (exchangeMeasureBelow P F new) := by
  let formula : Formula (α ⊕ Fin 1) := below (lift (exchangeMeasurePredicate P F)) (.var (.inr 0))
  have inst (key : OTerm α) : instantiate formula (emb key) = exchangeMeasureBelow P F key :=
    belowInstantiate (exchangeMeasurePredicate P F) key
  obtain ⟨e⟩ := same
  obtain ⟨d⟩ := earlier
  have first : Derivation B Γ (instantiate formula (emb old)) := by rw [inst]; exact d
  have next := Derivation.equalityElimination formula (emb old) (emb new) e first
  exact ⟨by simpa only [inst] using next⟩

private theorem lawWitness (P : ExchangeImagePrograms) (F : Program 1) (terms : Bool) (key : OTerm α)
    (v : Fin 4 → OTerm α) :
    (exchangeMeasureBody P F terms key).subst (Sum.elim FirstOrder.Language.Term.var (fun i => emb (v i))) =
      exchangeMeasureLaw P F terms key v := by
  have embTape : Sum.elim FirstOrder.Language.Term.var (fun i => emb (v i)) =
      (fun a => emb (Sum.elim FirstOrder.Language.Term.var v a)) := by
    funext a
    cases a <;> rfl
  rw [embTape]
  simp only [exchangeMeasureBody, lawSubst, witnessLift, FirstOrder.Language.Term.subst, Sum.elim_inr]

private theorem atUse (P : ExchangeImagePrograms) (F : Program 1) (terms : Bool) (key : OTerm α)
    (v : Fin 4 → OTerm α) (held : D B Γ (exchangeMeasureAt P F key)) :
    D B Γ (exchangeMeasureLaw P F terms key v) := by
  obtain ⟨both⟩ := held
  have block : D B Γ (ID1Completion.InternalClosedPrograms.allBlock (exchangeMeasureBody P F terms key)) := by
    cases terms
    · exact ⟨Derivation.conjunctionRight both⟩
    · exact ⟨Derivation.conjunctionLeft both⟩
  obtain ⟨law⟩ := elimination B α 4 Γ (exchangeMeasureBody P F terms key) (fun i => emb (v i)) block
  rw [lawWitness] at law
  exact ⟨law⟩

private theorem applyAt (P : ExchangeImagePrograms) (F : Program 1) (terms : Bool) (a b l r : OTerm α)
    (held : D B Γ (exchangeMeasureAt P F (pairTerm a b)))
    (sa : D B Γ (unary (imageSyntax P terms) (suc z) a))
    (sb : D B Γ (unary (imageSyntax P terms) (suc z) b))
    (edge : G B Γ (imageExchange P terms) (suc z) ![a,b])
    (ml : D B Γ (unary (physicalMeasure F terms) l a))
    (mr : D B Γ (unary (physicalMeasure F terms) r b)) :
    D B Γ (eqn l r) := by
  obtain ⟨use⟩ := atUse P F terms (pairTerm a b) ![a,b,l,r] held
  obtain ⟨leftSyntax⟩ := sa
  obtain ⟨rightSyntax⟩ := sb
  obtain ⟨related⟩ := edge
  obtain ⟨leftRun⟩ := ml
  obtain ⟨rightRun⟩ := mr
  exact ⟨Derivation.implicationElimination use (Derivation.conjunctionIntroduction
    (refl (pairTerm a b)) (Derivation.conjunctionIntroduction leftSyntax
      (Derivation.conjunctionIntroduction rightSyntax (Derivation.conjunctionIntroduction related
        (Derivation.conjunctionIntroduction leftRun rightRun)))))⟩

theorem exact_PreviousStructuralMeasure (P : ExchangeImagePrograms) (F : Program 1) (terms : Bool)
    (key a b l r : OTerm α)
    (lower : D B Γ (ltF (pairTerm a b) key))
    (earlier : D B Γ (exchangeMeasureBelow P F key))
    (sa : D B Γ (unary (imageSyntax P terms) (suc z) a))
    (sb : D B Γ (unary (imageSyntax P terms) (suc z) b))
    (edge : G B Γ (imageExchange P terms) (suc z) ![a,b])
    (ml : D B Γ (unary (physicalMeasure F terms) l a))
    (mr : D B Γ (unary (physicalMeasure F terms) r b)) :
    D B Γ (eqn l r) := by
  obtain ⟨all⟩ := earlier
  obtain ⟨less⟩ := lower
  have atPair := Derivation.universalElimination (emb (pairTerm a b)) all
  change Derivation B Γ (instantiate
    ((ltF (.var (.inr 0)) (key.relabel Sum.inl)).imp (exchangeMeasurePredicate P F)) (emb (pairTerm a b))) at atPair
  rw [belowElimSyntax, instantiateAt] at atPair
  exact applyAt P F terms a b l r ⟨Derivation.implicationElimination atPair less⟩ sa sb edge ml mr

private theorem blockStep (P : ExchangeImagePrograms) (F : Program 1) (terms : Bool) (key : OTerm α)
    (step : StructuralMeasureStep) (earlier : D B Γ (exchangeMeasureBelow P F key)) :
    D B Γ (ID1Completion.InternalClosedPrograms.allBlock (exchangeMeasureBody P F terms key)) := by
  let j : α → α ⊕ Fin 4 := Sum.inl
  let Δ := Γ.map (fun f => f.relabel j)
  let v : Fin 4 → OTerm (α ⊕ Fin 4) := fun i => .var (.inr i)
  apply introduction B α 4 Γ (exchangeMeasureBody P F terms key)
  let premise := exchangeMeasureFields P F terms (key.relabel j) v
  let a := v 0
  let b := v 1
  have prev : D B (premise :: Δ) (exchangeMeasureBelow P F (key.relabel j)) := by
    have inΔ : ∀ f ∈ Γ, f.relabel j ∈ premise :: Δ :=
      fun f h => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f,h,rfl⟩)
    simpa only [exchangeMeasureBelowRename] using renameInto earlier j (premise :: Δ) inΔ
  have src : Derivation B (premise :: Δ) premise := .hypothesis List.mem_cons_self
  have reverseRank : D B (premise :: Δ) (eqn (key.relabel j) (pairTerm a b)) :=
    ⟨symm (Derivation.conjunctionLeft src)⟩
  have same : D B (premise :: Δ) (exchangeMeasureBelow P F (pairTerm a b)) :=
    exchangeMeasureMoveBelow P F (key.relabel j) (pairTerm a b) reverseRank prev
  have tail := Derivation.conjunctionRight src
  have tail2 := Derivation.conjunctionRight tail
  have tail3 := Derivation.conjunctionRight tail2
  have tail4 := Derivation.conjunctionRight tail3
  obtain ⟨out⟩ := step P F terms B (α ⊕ Fin 4) (premise :: Δ) a b (v 2) (v 3) same
    ⟨Derivation.conjunctionLeft tail⟩ ⟨Derivation.conjunctionLeft tail2⟩ ⟨Derivation.conjunctionLeft tail3⟩
    ⟨Derivation.conjunctionLeft tail4⟩ ⟨Derivation.conjunctionRight tail4⟩
  exact ⟨Derivation.implicationIntroduction out⟩

theorem exact_StructuralMeasureInduction (step : StructuralMeasureStep) : OpenStructuralRawMeasure := by
  intro P F terms B α Γ a b l r sa sb edge ml mr
  let motive := exchangeMeasurePredicate P F (α := α)
  let key : OTerm (α ⊕ Fin 1) := .var (.inr 0)
  have localStep : D B (below (lift motive) key :: Γ.map weaken) motive := by
    change D B (below (lift (exchangeMeasurePredicate P F (α := α))) key :: Γ.map weaken) (exchangeMeasureAt P F key)
    rw [predicateLift P F]
    let Δ := exchangeMeasureBelow P F key :: Γ.map weaken
    have before : D B Δ (exchangeMeasureBelow P F key) := ⟨Derivation.hypothesis List.mem_cons_self⟩
    obtain ⟨termBlock⟩ := blockStep P F true key step before
    obtain ⟨argumentBlock⟩ := blockStep P F false key step before
    exact ⟨Derivation.conjunctionIntroduction termBlock argumentBlock⟩
  obtain ⟨all⟩ := strongInduction motive localStep
  have here := Derivation.universalElimination (emb (pairTerm a b)) all
  change Derivation B Γ (instantiate (exchangeMeasurePredicate P F) (emb (pairTerm a b))) at here
  rw [instantiateAt] at here
  exact applyAt P F terms a b l r ⟨here⟩ sa sb edge ml mr

#print axioms exact_PreviousStructuralMeasure
#print axioms exact_StructuralMeasureInduction

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureScopeProofV2
