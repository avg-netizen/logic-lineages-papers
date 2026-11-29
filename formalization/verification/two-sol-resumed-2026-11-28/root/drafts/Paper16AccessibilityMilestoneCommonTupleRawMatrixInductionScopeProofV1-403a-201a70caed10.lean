module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleRawMatrixInductionTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsBindingProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalStrongInductionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalStrongInductionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalFiniteBlocksSubstitutionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionClosureSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSourceIntroductionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePassWindowSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenAboveSentenceProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleRawMatrixInductionScopeProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalClosedProgramsBindingProof (introduction elimination)
open ID1Completion.InternalStrongInduction (below lift)
open ID1Completion.InternalStrongInductionProof (strongInduction)
open ID1Completion.InternalStrongInductionSyntaxProof (belowRename belowElimSyntax)
open ID1Completion.InternalFiniteBlocksSubstitutionProof (existsSubst)
open ID1Completion.InternalTagArithmeticSyntaxProof (emb bindEmbedding liftBind varBind eqnSubst sucSubst zSubst)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open ID1Completion.InternalRecursionClosureSyntaxProof (allBlockSubst liftedEmbedding conjunctionSubst)
open ID1Completion.InternalRawListRecursionSyntaxProof (programSubst)
open ID1Completion.InternalRecursionGraphSyntaxProof (witnessLift liftSubst)
open ID1Completion.InternalSourceIntroductionSyntaxProof (formulaRelabelAsSubst termRelabelAsSubst)
open ID1Completion.InternalAdditionLawsProof (impSubst)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalSparsePassWindowSyntaxProof (windowSubst)
open NumberedWindowInternalLiteralSingletonBoundOpenAboveSentenceProof (rawConsSubst)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixTargetsV1 (matrixContextAt)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneSharedExchangeRootMatrixDispatchTargetsV1 (rootMatrixResult)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andI andL andR)
open Paper16AccessibilityMilestoneCommonTupleRawMatrixInductionTargetsV1
attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem orSubst {α β : Type} (p q : Formula α) (ts : α → OTerm β) :
    (p ⊔ q).subst (fun a => emb (ts a)) =
      p.subst (fun a => emb (ts a)) ⊔ q.subst (fun a => emb (ts a)) := rfl

private theorem tape1Subst {α β : Type} (a : OTerm α) (ts : α → OTerm β) :
    (fun i : Fin 1 => ((![a] : Fin 1 → OTerm α) i).subst ts) = ![a.subst ts] := by
  funext i
  exact (Fin.cases rfl (fun k => Fin.elim0 k)) i

private theorem tape3Subst {α β : Type} (a b c : OTerm α) (ts : α → OTerm β) :
    (fun i : Fin 3 => ((![a,b,c] : Fin 3 → OTerm α) i).subst ts) = ![a.subst ts,b.subst ts,c.subst ts] := by
  funext i
  exact (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun k => Fin.elim0 k)))) i

private theorem tape4Subst {α β : Type} (a b c d : OTerm α) (ts : α → OTerm β) :
    (fun i : Fin 4 => ((![a,b,c,d] : Fin 4 → OTerm α) i).subst ts) = ![a.subst ts,b.subst ts,c.subst ts,d.subst ts] := by
  funext i
  exact (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun k => Fin.elim0 k))))) i

private theorem tape5Subst {α β : Type} (a b c d e : OTerm α) (ts : α → OTerm β) :
    (fun i : Fin 5 => ((![a,b,c,d,e] : Fin 5 → OTerm α) i).subst ts) = ![a.subst ts,b.subst ts,c.subst ts,d.subst ts,e.subst ts] := by
  funext i
  exact (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun k => Fin.elim0 k)))))) i

private theorem resultSubst {α β : Type} (strict : Bool) (raw : Program 5)
    (dst ty left fresh right : OTerm α) (ts : α → OTerm β) :
    (rootMatrixResult strict raw dst ty left fresh right).subst (fun a => emb (ts a)) =
      rootMatrixResult strict raw (dst.subst ts) (ty.subst ts) (left.subst ts)
        (fresh.subst ts) (right.subst ts) := by
  cases strict <;> simp only [rootMatrixResult,orSubst,eqnSubst,programSubst,tape5Subst,sucSubst,zSubst]

private theorem outputSubst {α β : Type} (strict : Bool) (raw : Program 5)
    (dst ty left right : OTerm α) (ts : α → OTerm β) :
    (rawMatrixOutput strict raw dst ty left right).subst (fun a => emb (ts a)) =
      rawMatrixOutput strict raw (dst.subst ts) (ty.subst ts) (left.subst ts) (right.subst ts) := by
  unfold rawMatrixOutput rawMatrixOutputBody
  rw [existsSubst,liftedEmbedding]
  simp only [resultSubst,liftSubst,Term.subst,Sum.elim_inr]

theorem rawMatrixOutputRename {α β : Type} (strict : Bool) (raw : Program 5)
    (dst ty left right : OTerm α) (j : α → β) :
    (rawMatrixOutput strict raw dst ty left right).relabel j =
      rawMatrixOutput strict raw (dst.relabel j) (ty.relabel j) (left.relabel j) (right.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (rawMatrixOutput strict raw dst ty left right).subst (fun a => emb (.var (j a))) = _
  rw [outputSubst]
  simp only [← termRelabelAsSubst]

private theorem beforeSubst {α β : Type} (Va : Program 1) (C : Program 4) (Q M : Program 3)
    (raw : Program 5) (strict : Bool) (w : OTerm α) (v : Fin 12 → OTerm α) (ts : α → OTerm β) :
    (rawMatrixBefore Va C Q M raw strict w v).subst (fun a => emb (ts a)) =
      rawMatrixBefore Va C Q M raw strict (w.subst ts) (fun i => (v i).subst ts) := by
  cases strict <;> simp only [rawMatrixBefore,conjunctionSubst,eqnSubst,namedTerm,rawConsSubst,
    NumberedWindowInternalSparsePathEnvelopeTargets.rawCons,
    ID1Completion.InternalAdditionLawsProof.addSubst,ID1Completion.InternalMultiplicationLawsProof.mulSubst,
    ID1Completion.InternalComputabilityApplicationSyntaxProof.numeralSubst,
    unary,parserGraph,matrixContextAt,matrixColumnReport,programSubst,tape1Subst,tape3Subst,tape4Subst,tape5Subst,
    windowSubst,sucSubst,zSubst]

private theorem lawSubst {α β : Type} (Va : Program 1) (C : Program 4) (Q M : Program 3)
    (raw : Program 5) (strict : Bool) (w : OTerm α) (v : Fin 12 → OTerm α) (ts : α → OTerm β) :
    (rawMatrixLaw Va C Q M raw strict w v).subst (fun a => emb (ts a)) =
      rawMatrixLaw Va C Q M raw strict (w.subst ts) (fun i => (v i).subst ts) := by
  simp only [rawMatrixLaw,impSubst,beforeSubst,outputSubst]

private theorem atSubst {α β : Type} (Va : Program 1) (C : Program 4) (Q M : Program 3)
    (raw : Program 5) (strict : Bool) (w : OTerm α) (ts : α → OTerm β) :
    (rawMatrixAt Va C Q M raw strict w).subst (fun a => emb (ts a)) =
      rawMatrixAt Va C Q M raw strict (w.subst ts) := by
  unfold rawMatrixAt rawMatrixBody
  rw [allBlockSubst,liftedEmbedding,lawSubst]
  simp only [liftSubst,Term.subst,Sum.elim_inr]

private theorem atRename {α β : Type} (Va : Program 1) (C : Program 4) (Q M : Program 3)
    (raw : Program 5) (strict : Bool) (w : OTerm α) (j : α → β) :
    (rawMatrixAt Va C Q M raw strict w).relabel j = rawMatrixAt Va C Q M raw strict (w.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (rawMatrixAt Va C Q M raw strict w).subst (fun a => emb (.var (j a))) = _
  rw [atSubst]
  simp only [← termRelabelAsSubst]

theorem rawMatrixBelowRename {α β : Type} (Va : Program 1) (C : Program 4) (Q M : Program 3)
    (raw : Program 5) (strict : Bool) (w : OTerm α) (j : α → β) :
    (rawMatrixBelow Va C Q M raw strict w).relabel j = rawMatrixBelow Va C Q M raw strict (w.relabel j) := by
  unfold rawMatrixBelow
  rw [belowRename]
  unfold rawMatrixPredicate
  rw [atRename]
  rfl

private theorem instantiateAt (Va : Program 1) (C : Program 4) (Q M : Program 3)
    (raw : Program 5) (strict : Bool) (w : OTerm α) :
    instantiate (rawMatrixPredicate Va C Q M raw strict) (emb w) = rawMatrixAt Va C Q M raw strict w := by
  rw [rawMatrixPredicate,instantiate,bindEmbedding,atSubst]
  simp only [varBind]

private theorem predicateLift (Va : Program 1) (C : Program 4) (Q M : Program 3)
    (raw : Program 5) (strict : Bool) :
    lift (rawMatrixPredicate Va C Q M raw strict (α := α)) =
      rawMatrixPredicate Va C Q M raw strict (α := α ⊕ Fin 1) := by
  unfold lift rawMatrixPredicate
  rw [atRename]
  rfl

private theorem lawWitness (Va : Program 1) (C : Program 4) (Q M : Program 3)
    (raw : Program 5) (strict : Bool) (w : OTerm α) (v : Fin 12 → OTerm α) :
    (rawMatrixBody Va C Q M raw strict w).subst (Sum.elim FirstOrder.Language.Term.var (fun i => emb (v i))) =
      rawMatrixLaw Va C Q M raw strict w v := by
  have embTape : Sum.elim FirstOrder.Language.Term.var (fun i => emb (v i)) =
      (fun a => emb (Sum.elim FirstOrder.Language.Term.var v a)) := by
    funext a
    cases a <;> rfl
  rw [embTape]
  simp only [rawMatrixBody,lawSubst,witnessLift,Term.subst,Sum.elim_inr]

theorem rawMatrixOutputIntro (strict : Bool) (raw : Program 5)
    (dst ty left fresh right : OTerm α)
    (held : D B Γ (rootMatrixResult strict raw dst ty left fresh right)) :
    D B Γ (rawMatrixOutput strict raw dst ty left right) := by
  obtain ⟨h⟩ := held
  apply Nonempty.intro
  apply Derivation.existentialIntroduction (emb fresh)
  change Derivation B Γ (instantiate (rawMatrixOutputBody strict raw dst ty left right) (emb fresh))
  rw [instantiate,bindEmbedding,rawMatrixOutputBody,resultSubst]
  simp only [liftBind,varBind]
  exact h

theorem rawMatrixOutputOpen (strict : Bool) (raw : Program 5)
    (dst ty left right : OTerm α) (goal : Formula α)
    (held : D B Γ (rawMatrixOutput strict raw dst ty left right))
    (use : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (fresh : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      D B Δ (rootMatrixResult strict raw (dst.relabel j) (ty.relabel j)
        (left.relabel j) fresh (right.relabel j)) → D B Δ (goal.relabel j)) : D B Γ goal := by
  obtain ⟨h⟩ := held
  let j : α → α ⊕ Fin 1 := Sum.inl
  let row := rawMatrixOutputBody strict raw dst ty left right
  let Δ := row :: Γ.map (fun f => f.relabel j)
  obtain ⟨used⟩ := use (α ⊕ Fin 1) j Δ (.var (.inr 0))
    (fun p mem => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p,mem,rfl⟩))
    ⟨.hypothesis List.mem_cons_self⟩
  exact ⟨.existentialElimination h used⟩

private theorem atUse (Va : Program 1) (C : Program 4) (Q M : Program 3)
    (raw : Program 5) (strict : Bool) (w : OTerm α) (v : Fin 12 → OTerm α)
    (held : D B Γ (rawMatrixAt Va C Q M raw strict w))
    (facts : D B Γ (rawMatrixBefore Va C Q M raw strict w v)) :
    D B Γ (rawMatrixOutput strict raw (v 5) (v 6) (v 9) (v 10)) := by
  obtain ⟨law⟩ := elimination B α 12 Γ (rawMatrixBody Va C Q M raw strict w) (fun i => emb (v i)) held
  rw [lawWitness] at law
  obtain ⟨f⟩ := facts
  exact ⟨Derivation.implicationElimination law f⟩

theorem exact_PreviousScopedRawMatrix (Va : Program 1) (C : Program 4) (Q M : Program 3)
    (raw : Program 5) (strict : Bool) (w child : OTerm α) (v : Fin 12 → OTerm α)
    (lower : D B Γ (ltF child w)) (earlier : D B Γ (rawMatrixBelow Va C Q M raw strict w))
    (facts : D B Γ (rawMatrixBefore Va C Q M raw strict child v)) :
    D B Γ (rawMatrixOutput strict raw (v 5) (v 6) (v 9) (v 10)) := by
  obtain ⟨all⟩ := earlier
  obtain ⟨less⟩ := lower
  have childLaw := Derivation.universalElimination (emb child) all
  change Derivation B Γ (instantiate
    ((ltF (.var (.inr 0)) (w.relabel Sum.inl)).imp (rawMatrixPredicate Va C Q M raw strict))
      (emb child)) at childLaw
  rw [belowElimSyntax,instantiateAt] at childLaw
  exact atUse Va C Q M raw strict child v ⟨Derivation.implicationElimination childLaw less⟩ facts

private theorem blockStep (Va : Program 1) (C : Program 4) (Q M : Program 3)
    (raw : Program 5) (strict : Bool) (w : OTerm α)
    (step : ScopedRawMatrixStep Va C Q M raw strict)
    (earlier : D B Γ (rawMatrixBelow Va C Q M raw strict w)) :
    D B Γ (rawMatrixAt Va C Q M raw strict w) := by
  let j : α → α ⊕ Fin 12 := Sum.inl
  let Δ := Γ.map (fun f => f.relabel j)
  let v : Fin 12 → OTerm (α ⊕ Fin 12) := fun i => .var (.inr i)
  apply introduction B α 12 Γ (rawMatrixBody Va C Q M raw strict w)
  let premise := rawMatrixBefore Va C Q M raw strict (w.relabel j) v
  have keep : ∀ f ∈ Γ, f.relabel j ∈ premise :: Δ :=
    fun f h => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f,h,rfl⟩)
  have prev : D B (premise :: Δ) (rawMatrixBelow Va C Q M raw strict (w.relabel j)) := by
    simpa only [rawMatrixBelowRename] using renameInto earlier j (premise :: Δ) keep
  obtain ⟨done⟩ := step B (α ⊕ Fin 12) (premise :: Δ) (w.relabel j) v prev
    ⟨Derivation.hypothesis List.mem_cons_self⟩
  exact ⟨Derivation.implicationIntroduction done⟩

theorem exact_ScopedRawMatrixFromStep (Va : Program 1) (C : Program 4) (Q M : Program 3)
    (raw : Program 5) (strict : Bool) (step : ScopedRawMatrixStep Va C Q M raw strict)
    (w : OTerm α) (v : Fin 12 → OTerm α)
    (facts : D B Γ (rawMatrixBefore Va C Q M raw strict w v)) :
    D B Γ (rawMatrixOutput strict raw (v 5) (v 6) (v 9) (v 10)) := by
  let motive := rawMatrixPredicate Va C Q M raw strict (α := α)
  let key : OTerm (α ⊕ Fin 1) := .var (.inr 0)
  have localStep : D B (below (lift motive) key :: Γ.map weaken) motive := by
    change D B (below (lift (rawMatrixPredicate Va C Q M raw strict (α := α))) key :: Γ.map weaken)
      (rawMatrixAt Va C Q M raw strict key)
    rw [predicateLift]
    exact blockStep Va C Q M raw strict key step ⟨Derivation.hypothesis List.mem_cons_self⟩
  obtain ⟨all⟩ := strongInduction motive localStep
  have here := Derivation.universalElimination (emb w) all
  change Derivation B Γ (instantiate (rawMatrixPredicate Va C Q M raw strict) (emb w)) at here
  rw [instantiateAt] at here
  exact atUse Va C Q M raw strict w v ⟨here⟩ facts
#print axioms rawMatrixOutputRename
#print axioms rawMatrixBelowRename
#print axioms rawMatrixOutputIntro
#print axioms rawMatrixOutputOpen
#print axioms exact_PreviousScopedRawMatrix
#print axioms exact_ScopedRawMatrixFromStep
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleRawMatrixInductionScopeProofV1
