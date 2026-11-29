module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalEarlierScopeTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePassWindowSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsBindingProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalStrongInductionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalStrongInductionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionClosureSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSourceIntroductionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAdditionLawsProof

/-! Original object-language strong induction for the earlier-window introduction law.
The target freezes the forward order of the actual lexical and native window reports. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalEarlierScopeProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalClosedProgramsBindingProof (introduction elimination)
open ID1Completion.InternalStrongInduction (below lift)
open ID1Completion.InternalStrongInductionProof (strongInduction)
open ID1Completion.InternalStrongInductionSyntaxProof (belowRename belowElimSyntax)
open ID1Completion.InternalTagArithmeticSyntaxProof (emb bindEmbedding sucSubst varBind)
open ID1Completion.InternalRecursionClosureSyntaxProof (allBlockSubst liftedEmbedding)
open ID1Completion.InternalRawListRecursionSyntaxProof (programSubst consTermSubst emptySubst)
open ID1Completion.InternalRecursionGraphSyntaxProof (witnessLift liftSubst)
open ID1Completion.InternalSourceIntroductionSyntaxProof (formulaRelabelAsSubst termRelabelAsSubst)
open ID1Completion.InternalAdditionLawsProof (impSubst)
open ID1Completion.InternalApplicationCertificateConstructors (graph2)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePassWindowSyntaxProof (windowSubst)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicTargetsV1 (lexicalWindowReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (LexicalPrograms lexicalReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalEarlierScopeTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

abbrev D (B : Positive (Fin 1)) (Γ : List (Formula α)) (q : Formula α) :=
  Nonempty (Derivation B Γ q)

private theorem lawSubst {β : Type} (P : LexicalPrograms) (Q : Program 3) (raw ctx ty : OTerm α)
    (ts : α → OTerm β) :
    (earlierLexicalLaw P Q raw ctx ty).subst (fun a => emb (ts a)) =
      earlierLexicalLaw P Q (raw.subst ts) (ctx.subst ts) (ty.subst ts) := by
  simp only [earlierLexicalLaw,impSubst,windowSubst,lexicalReport,lexicalWindowReport,graph2,
    programSubst,consTermSubst,emptySubst,sucSubst]

private theorem atSubst {β : Type} (P : LexicalPrograms) (Q : Program 3) (raw : OTerm α) (ts : α → OTerm β) :
    (earlierLexicalAt P Q raw).subst (fun a => emb (ts a)) = earlierLexicalAt P Q (raw.subst ts) := by
  unfold earlierLexicalAt earlierLexicalBody
  rw [allBlockSubst,liftedEmbedding,lawSubst]
  simp only [liftSubst,Term.subst,Sum.elim_inr]

private theorem atRename {β : Type} (P : LexicalPrograms) (Q : Program 3) (raw : OTerm α) (j : α → β) :
    (earlierLexicalAt P Q raw).relabel j = earlierLexicalAt P Q (raw.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (earlierLexicalAt P Q raw).subst (fun a => emb (.var (j a))) = _
  rw [atSubst]
  simp only [← termRelabelAsSubst]

theorem earlierLexicalBelowRename {β : Type} (P : LexicalPrograms) (Q : Program 3) (raw : OTerm α) (j : α → β) :
    (earlierLexicalBelow P Q raw).relabel j = earlierLexicalBelow P Q (raw.relabel j) := by
  unfold earlierLexicalBelow
  rw [belowRename]
  unfold earlierLexicalPredicate
  rw [atRename]
  rfl

private theorem instantiateAt (P : LexicalPrograms) (Q : Program 3) (raw : OTerm α) :
    instantiate (earlierLexicalPredicate P Q) (emb raw) = earlierLexicalAt P Q raw := by
  rw [earlierLexicalPredicate,instantiate,bindEmbedding,atSubst]
  simp only [varBind]

private theorem predicateLift (P : LexicalPrograms) (Q : Program 3) :
    lift (earlierLexicalPredicate P Q (α := α)) = earlierLexicalPredicate P Q (α := α ⊕ Fin 1) := by
  unfold lift earlierLexicalPredicate
  rw [atRename]
  rfl

theorem exact_EarlierLexicalIntro (P : LexicalPrograms) (Q : Program 3) (raw : OTerm α)
    (row : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (ctx ty : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) → D B Δ (earlierLexicalLaw P Q (raw.relabel j) ctx ty)) :
    D B Γ (earlierLexicalAt P Q raw) := by
  apply introduction B α 2 Γ (earlierLexicalBody P Q raw)
  exact row (α ⊕ Fin 2) Sum.inl _ (.var (.inr 0)) (.var (.inr 1))
    (fun f h => List.mem_map.mpr ⟨f,h,rfl⟩)

theorem exact_EarlierLexicalAt (P : LexicalPrograms) (Q : Program 3) (raw ctx ty : OTerm α)
    (held : D B Γ (earlierLexicalAt P Q raw)) (source : D B Γ (lexicalReport P ctx raw ty)) :
    D B Γ (windowAt Q ctx ty raw) := by
  let vals : Fin 2 → OTerm α := ![ctx,ty]
  obtain ⟨proof⟩ := elimination B α 2 Γ (earlierLexicalBody P Q raw) (fun i => emb (vals i)) held
  have embTape :
      Sum.elim FirstOrder.Language.Term.var (fun i => emb (vals i)) =
        (fun a => emb (Sum.elim FirstOrder.Language.Term.var vals a)) := by
    funext a
    cases a <;> rfl
  rw [embTape] at proof
  simp only [earlierLexicalBody,lawSubst,witnessLift,Term.subst,Sum.elim_inr] at proof
  exact source.map (Derivation.implicationElimination proof)

theorem exact_EarlierLexicalEarlier (P : LexicalPrograms) (Q : Program 3) (raw child ctx ty : OTerm α)
    (lower : D B Γ (ltF child raw)) (before : D B Γ (earlierLexicalBelow P Q raw))
    (source : D B Γ (lexicalReport P ctx child ty)) : D B Γ (windowAt Q ctx ty child) := by
  obtain ⟨all⟩ := before
  obtain ⟨less⟩ := lower
  have form := Derivation.universalElimination (emb child) all
  change Derivation B Γ (instantiate
    ((ltF (.var (.inr 0)) (raw.relabel Sum.inl)).imp (earlierLexicalPredicate P Q)) (emb child)) at form
  rw [belowElimSyntax,instantiateAt] at form
  exact exact_EarlierLexicalAt P Q child ctx ty ⟨.implicationElimination form less⟩ source

theorem exact_EarlierLexicalInduction (P : LexicalPrograms) (Q : Program 3) (raw : OTerm α)
    (step : ∀ (β : Type) (Δ : List (Formula β)) (r : OTerm β),
      D B Δ (earlierLexicalBelow P Q r) → D B Δ (earlierLexicalAt P Q r)) :
    D B Γ (earlierLexicalAt P Q raw) := by
  let n : OTerm (α ⊕ Fin 1) := .var (.inr 0)
  let motive := earlierLexicalPredicate P Q (α := α)
  have localStep : D B (below (lift motive) n :: Γ.map weaken) motive := by
    rw [predicateLift P Q]
    exact step (α ⊕ Fin 1) _ n ⟨.hypothesis List.mem_cons_self⟩
  obtain ⟨all⟩ := strongInduction motive localStep
  have here := Derivation.universalElimination (emb raw) all
  change Derivation B Γ (instantiate (earlierLexicalPredicate P Q) (emb raw)) at here
  rw [instantiateAt] at here
  exact ⟨here⟩

#print axioms exact_EarlierLexicalIntro
#print axioms exact_EarlierLexicalAt
#print axioms exact_EarlierLexicalEarlier
#print axioms exact_EarlierLexicalInduction

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalEarlierScopeProofV1
