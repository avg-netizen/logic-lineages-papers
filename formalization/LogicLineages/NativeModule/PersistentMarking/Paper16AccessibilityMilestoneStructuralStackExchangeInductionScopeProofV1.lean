module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeInductionTargetsV1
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

/-! Simultaneous original-calculus induction, with actual formulas in both columns. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeInductionScopeProofV1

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

private theorem disjSubst {β : Type} (p q : Formula α) (ts : α → ID1Completion.InternalCalculus.Term β) :
    (p ⊔ q).subst ts = p.subst ts ⊔ q.subst ts := by
  change ((p.not).imp q).subst ts = ((p.subst ts).not).imp (q.subst ts)
  rw [impSubst]
  rfl

private theorem columnSubst {β : Type} (P : ExchangeImagePrograms) (terms : Bool)
    (input depth raw out : OTerm α) (ts : α → OTerm β) :
    (matrixColumnReport terms P.bound input depth raw out).subst (fun a => emb (ts a)) =
      matrixColumnReport terms P.bound (input.subst ts) (depth.subst ts) (raw.subst ts) (out.subst ts) := by
  cases terms <;> simp only [matrixColumnReport, Bool.false_eq_true, if_false, if_true,
    programSubst, matrixFusionInputsSubst, sucSubst]

private theorem lawSubst {β : Type} (P : ExchangeImagePrograms) (terms : Bool)
    (key : OTerm α) (v : Fin 6 → OTerm α) (ts : α → OTerm β) :
    (exchangeImageLaw P terms key v).subst (fun a => emb (ts a)) =
      exchangeImageLaw P terms (key.subst ts) (fun i => (v i).subst ts) := by
  simp only [exchangeImageLaw, exchangeImagePremises, rawExchangeImage, impSubst, conjunctionSubst,
    disjSubst, ID1Completion.InternalTagArithmeticSyntaxProof.eqnSubst, pairTerm, addSubst, mulSubst,
    unarySubst, programSubst, pairSubst, sucSubst, zSubst, columnSubst]

private theorem bodySubst {β : Type} (P : ExchangeImagePrograms) (terms : Bool)
    (key : OTerm α) (ts : α → OTerm β) :
    (ID1Completion.InternalClosedPrograms.allBlock (exchangeImageBody P terms key)).subst (fun a => emb (ts a)) =
      ID1Completion.InternalClosedPrograms.allBlock (exchangeImageBody P terms (key.subst ts)) := by
  unfold exchangeImageBody
  rw [allBlockSubst, liftedEmbedding, lawSubst]
  simp only [liftSubst, FirstOrder.Language.Term.subst, Sum.elim_inr]

private theorem atSubst {β : Type} (P : ExchangeImagePrograms) (key : OTerm α) (ts : α → OTerm β) :
    (exchangeImageAt P key).subst (fun a => emb (ts a)) = exchangeImageAt P (key.subst ts) := by
  simp only [exchangeImageAt, conjunctionSubst, bodySubst]

private theorem atRename {β : Type} (P : ExchangeImagePrograms) (key : OTerm α) (j : α → β) :
    (exchangeImageAt P key).relabel j = exchangeImageAt P (key.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (exchangeImageAt P key).subst (fun a => emb (.var (j a))) = _
  rw [atSubst]
  simp only [← termRelabelAsSubst]

theorem exchangeImageBelowRename {β : Type} (P : ExchangeImagePrograms) (key : OTerm α) (j : α → β) :
    (exchangeImageBelow P key).relabel j = exchangeImageBelow P (key.relabel j) := by
  unfold exchangeImageBelow
  rw [belowRename]
  unfold exchangeImagePredicate
  rw [atRename]
  rfl

private theorem instantiateAt (P : ExchangeImagePrograms) (key : OTerm α) :
    instantiate (exchangeImagePredicate P) (emb key) = exchangeImageAt P key := by
  rw [exchangeImagePredicate, instantiate, bindEmbedding, atSubst]
  simp only [varBind]

private theorem predicateLift (P : ExchangeImagePrograms) :
    lift (exchangeImagePredicate P (α := α)) = exchangeImagePredicate P (α := α ⊕ Fin 1) := by
  unfold lift exchangeImagePredicate
  rw [atRename]
  rfl

theorem exchangeImageMoveBelow (P : ExchangeImagePrograms) (old new : OTerm α)
    (same : D B Γ (eqn old new)) (earlier : D B Γ (exchangeImageBelow P old)) :
    D B Γ (exchangeImageBelow P new) := by
  let formula : Formula (α ⊕ Fin 1) := below (lift (exchangeImagePredicate P)) (.var (.inr 0))
  have inst (key : OTerm α) : instantiate formula (emb key) = exchangeImageBelow P key :=
    belowInstantiate (exchangeImagePredicate P) key
  obtain ⟨e⟩ := same
  obtain ⟨d⟩ := earlier
  have first : Derivation B Γ (instantiate formula (emb old)) := by rw [inst]; exact d
  have next := Derivation.equalityElimination formula (emb old) (emb new) e first
  exact ⟨by simpa only [inst] using next⟩

private theorem lawWitness (P : ExchangeImagePrograms) (terms : Bool) (key : OTerm α)
    (v : Fin 6 → OTerm α) :
    (exchangeImageBody P terms key).subst (Sum.elim FirstOrder.Language.Term.var (fun i => emb (v i))) =
      exchangeImageLaw P terms key v := by
  have embTape : Sum.elim FirstOrder.Language.Term.var (fun i => emb (v i)) =
      (fun a => emb (Sum.elim FirstOrder.Language.Term.var v a)) := by
    funext a
    cases a <;> rfl
  rw [embTape]
  simp only [exchangeImageBody, lawSubst, witnessLift, FirstOrder.Language.Term.subst, Sum.elim_inr]

private theorem atUse (P : ExchangeImagePrograms) (terms : Bool) (key : OTerm α)
    (v : Fin 6 → OTerm α) (held : D B Γ (exchangeImageAt P key)) :
    D B Γ (exchangeImageLaw P terms key v) := by
  obtain ⟨both⟩ := held
  have block : D B Γ (ID1Completion.InternalClosedPrograms.allBlock (exchangeImageBody P terms key)) := by
    cases terms
    · exact ⟨Derivation.conjunctionRight both⟩
    · exact ⟨Derivation.conjunctionLeft both⟩
  obtain ⟨law⟩ := elimination B α 6 Γ (exchangeImageBody P terms key) (fun i => emb (v i)) block
  rw [lawWitness] at law
  exact ⟨law⟩

private theorem applyAt (P : ExchangeImagePrograms) (terms : Bool) (a b input depth l r : OTerm α)
    (held : D B Γ (exchangeImageAt P (pairTerm a b)))
    (sa : D B Γ (unary (imageSyntax P terms) (suc z) a))
    (sb : D B Γ (unary (imageSyntax P terms) (suc z) b))
    (edge : G B Γ (imageExchange P terms) (suc z) ![a,b])
    (ml : D B Γ (matrixColumnReport terms P.bound input depth a l))
    (mr : D B Γ (matrixColumnReport terms P.bound input depth b r)) :
    D B Γ (rawExchangeImage (imageExchange P terms) l r) := by
  obtain ⟨use⟩ := atUse P terms (pairTerm a b) ![a,b,input,depth,l,r] held
  obtain ⟨leftSyntax⟩ := sa
  obtain ⟨rightSyntax⟩ := sb
  obtain ⟨related⟩ := edge
  obtain ⟨leftRun⟩ := ml
  obtain ⟨rightRun⟩ := mr
  exact ⟨Derivation.implicationElimination use (Derivation.conjunctionIntroduction
    (refl (pairTerm a b)) (Derivation.conjunctionIntroduction leftSyntax
      (Derivation.conjunctionIntroduction rightSyntax (Derivation.conjunctionIntroduction related
        (Derivation.conjunctionIntroduction leftRun rightRun)))))⟩

theorem exact_PreviousExchangeImage (P : ExchangeImagePrograms) (terms : Bool)
    (key a b input depth l r : OTerm α)
    (lower : D B Γ (ltF (pairTerm a b) key))
    (earlier : D B Γ (exchangeImageBelow P key))
    (sa : D B Γ (unary (imageSyntax P terms) (suc z) a))
    (sb : D B Γ (unary (imageSyntax P terms) (suc z) b))
    (edge : G B Γ (imageExchange P terms) (suc z) ![a,b])
    (ml : D B Γ (matrixColumnReport terms P.bound input depth a l))
    (mr : D B Γ (matrixColumnReport terms P.bound input depth b r)) :
    D B Γ (rawExchangeImage (imageExchange P terms) l r) := by
  obtain ⟨all⟩ := earlier
  obtain ⟨less⟩ := lower
  have atPair := Derivation.universalElimination (emb (pairTerm a b)) all
  change Derivation B Γ (instantiate
    ((ltF (.var (.inr 0)) (key.relabel Sum.inl)).imp (exchangeImagePredicate P)) (emb (pairTerm a b))) at atPair
  rw [belowElimSyntax, instantiateAt] at atPair
  exact applyAt P terms a b input depth l r ⟨Derivation.implicationElimination atPair less⟩ sa sb edge ml mr

private theorem blockStep (P : ExchangeImagePrograms) (terms : Bool) (key : OTerm α)
    (step : ExchangeImagesStep) (earlier : D B Γ (exchangeImageBelow P key)) :
    D B Γ (ID1Completion.InternalClosedPrograms.allBlock (exchangeImageBody P terms key)) := by
  let j : α → α ⊕ Fin 6 := Sum.inl
  let Δ := Γ.map (fun f => f.relabel j)
  let v : Fin 6 → OTerm (α ⊕ Fin 6) := fun i => .var (.inr i)
  apply introduction B α 6 Γ (exchangeImageBody P terms key)
  let premise := exchangeImagePremises P terms (key.relabel j) v
  let a := v 0
  let b := v 1
  have prev : D B (premise :: Δ) (exchangeImageBelow P (key.relabel j)) := by
    have inΔ : ∀ f ∈ Γ, f.relabel j ∈ premise :: Δ :=
      fun f h => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f,h,rfl⟩)
    simpa only [exchangeImageBelowRename] using renameInto earlier j (premise :: Δ) inΔ
  have src : Derivation B (premise :: Δ) premise := .hypothesis List.mem_cons_self
  have reverseRank : D B (premise :: Δ) (eqn (key.relabel j) (pairTerm a b)) :=
    ⟨symm (Derivation.conjunctionLeft src)⟩
  have same : D B (premise :: Δ) (exchangeImageBelow P (pairTerm a b)) :=
    exchangeImageMoveBelow P (key.relabel j) (pairTerm a b) reverseRank prev
  have tail := Derivation.conjunctionRight src
  have tail2 := Derivation.conjunctionRight tail
  have tail3 := Derivation.conjunctionRight tail2
  have tail4 := Derivation.conjunctionRight tail3
  obtain ⟨out⟩ := step P terms B (α ⊕ Fin 6) (premise :: Δ) a b (v 2) (v 3) (v 4) (v 5) same
    ⟨Derivation.conjunctionLeft tail⟩ ⟨Derivation.conjunctionLeft tail2⟩ ⟨Derivation.conjunctionLeft tail3⟩
    ⟨Derivation.conjunctionLeft tail4⟩ ⟨Derivation.conjunctionRight tail4⟩
  exact ⟨Derivation.implicationIntroduction out⟩

theorem exact_ExchangeImagesInduction (step : ExchangeImagesStep) : OpenExchangeMatrixImages := by
  intro P terms B α Γ a b input depth l r sa sb edge ml mr
  let motive := exchangeImagePredicate P (α := α)
  let key : OTerm (α ⊕ Fin 1) := .var (.inr 0)
  have localStep : D B (below (lift motive) key :: Γ.map weaken) motive := by
    change D B (below (lift (exchangeImagePredicate P (α := α))) key :: Γ.map weaken) (exchangeImageAt P key)
    rw [predicateLift P]
    let Δ := exchangeImageBelow P key :: Γ.map weaken
    have before : D B Δ (exchangeImageBelow P key) := ⟨Derivation.hypothesis List.mem_cons_self⟩
    obtain ⟨termBlock⟩ := blockStep P true key step before
    obtain ⟨argumentBlock⟩ := blockStep P false key step before
    exact ⟨Derivation.conjunctionIntroduction termBlock argumentBlock⟩
  obtain ⟨all⟩ := strongInduction motive localStep
  have here := Derivation.universalElimination (emb (pairTerm a b)) all
  change Derivation B Γ (instantiate (exchangeImagePredicate P) (emb (pairTerm a b))) at here
  rw [instantiateAt] at here
  exact applyAt P terms a b input depth l r ⟨here⟩ sa sb edge ml mr

#print axioms exact_PreviousExchangeImage
#print axioms exact_ExchangeImagesInduction

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeInductionScopeProofV1
