module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalPrefixSlotTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionScopeProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsBindingProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionClosureSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalQuotientComparisonSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSourceIntroductionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationStepPeelSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalPrefixSlotScopeProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalClosedProgramsBindingProof (introduction elimination)
open ID1Completion.InternalTagArithmeticSyntaxProof
  (emb bindEmbedding sucSubst zSubst varBind nextTerm nextEmbedding)
open ID1Completion.InternalRecursionClosureSyntaxProof (allBlockSubst liftedEmbedding conjunctionSubst)
open ID1Completion.InternalRawListRecursionSyntaxProof (programSubst)
open ID1Completion.InternalRecursionGraphSyntaxProof (witnessLift liftSubst)
open ID1Completion.InternalQuotientComparisonSyntaxProof (orderSubst)
open ID1Completion.InternalSourceIntroductionSyntaxProof (termRelabelAsSubst formulaRelabelAsSubst)
open ID1Completion.InternalAdditionLawsProof (impSubst addSubst)
open ID1Completion.InternalApplicationStepPeelSupportProof (andIntro)
open ID1Completion.InternalTagArithmeticSupportProof (natInduction)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionScopeProofV1 (matrixFusionInputsSubst)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixTargetsV1 (matrixContextAt)
open Paper16AccessibilityMilestoneStructuralStackPrefixContextTargetsV1 (prefixContext)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalPrefixSlotTargetsV1

attribute [local irreducible] programGraph

private theorem fourInputsSubst {α β : Type} (a b c d : OTerm α) (ts : α → OTerm β) :
    (fun i : Fin 4 => ((![a,b,c,d] : Fin 4 → OTerm α) i).subst ts) =
      ![a.subst ts,b.subst ts,c.subst ts,d.subst ts] := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)))) i

private theorem imageSubst {α β : Type} (R : Program 2) (shift : Bool)
    (cutoff input src dst index ty : OTerm α) (ts : α → OTerm β) :
    (lexicalPrefixSlotImage R shift cutoff input src dst index ty).subst (fun a => emb (ts a)) =
      lexicalPrefixSlotImage R shift (cutoff.subst ts) (input.subst ts) (src.subst ts)
        (dst.subst ts) (index.subst ts) (ty.subst ts) := by
  cases shift <;> simp only [lexicalPrefixSlotImage,lexicalPrefixOrder,lexicalShiftIndex,lexicalSlotAt,
    matrixContextAt,Bool.false_eq_true,if_false,if_true,impSubst,conjunctionSubst,programSubst,
    matrixFusionInputsSubst,fourInputsSubst,orderSubst,sucSubst,zSubst,addSubst]

private theorem rowSubst {α β : Type} (R : Program 2) (shift : Bool)
    (cutoff : OTerm α) (ts : α → OTerm β) :
    (lexicalPrefixSlotAt R shift cutoff).subst (fun a => emb (ts a)) =
      lexicalPrefixSlotAt R shift (cutoff.subst ts) := by
  unfold lexicalPrefixSlotAt lexicalPrefixSlotBody
  rw [allBlockSubst,liftedEmbedding]
  simp only [imageSubst,liftSubst,FirstOrder.Language.Term.subst,Sum.elim_inr]

theorem prefixSlotRowRename {α β : Type} (R : Program 2) (shift : Bool)
    (cutoff : OTerm α) (j : α → β) :
    (lexicalPrefixSlotAt R shift cutoff).relabel j = lexicalPrefixSlotAt R shift (cutoff.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (lexicalPrefixSlotAt R shift cutoff).subst (fun a => emb (.var (j a))) = _
  rw [rowSubst]
  simp only [← termRelabelAsSubst]

private theorem bodyWitness {α : Type} (R : Program 2) (shift : Bool)
    (cutoff : OTerm α) (v : Fin 5 → OTerm α) :
    (lexicalPrefixSlotBody R shift cutoff).subst
      (Sum.elim FirstOrder.Language.Term.var (fun i => emb (v i))) =
      lexicalPrefixSlotImage R shift cutoff (v 0) (v 1) (v 2) (v 3) (v 4) := by
  have he : Sum.elim FirstOrder.Language.Term.var (fun i => emb (v i)) =
      (fun a => emb (Sum.elim FirstOrder.Language.Term.var v a)) := by
    funext a
    cases a <;> rfl
  rw [he]
  simp only [lexicalPrefixSlotBody,imageSubst,witnessLift,FirstOrder.Language.Term.subst,Sum.elim_inr]

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

theorem exact_PrefixSlotRowIntro (R : Program 2) (shift : Bool) (cutoff : OTerm α)
    (localProof : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (v : Fin 5 → OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (lexicalPrefixSlotImage R shift (cutoff.relabel j) (v 0) (v 1) (v 2) (v 3) (v 4))) :
    D B Γ (lexicalPrefixSlotAt R shift cutoff) := by
  let β := α ⊕ Fin 5
  let j : α → β := Sum.inl
  let Δ := Γ.map (fun f => f.relabel j)
  let v : Fin 5 → OTerm β := fun i => .var (.inr i)
  have keep : ∀ f ∈ Γ, f.relabel j ∈ Δ := fun f h => List.mem_map.mpr ⟨f,h,rfl⟩
  exact introduction B α 5 Γ (lexicalPrefixSlotBody R shift cutoff) (localProof β j Δ v keep)

theorem exact_PrefixSlotRowUse (R : Program 2) (shift : Bool)
    (cutoff input src dst index ty : OTerm α)
    (row : D B Γ (lexicalPrefixSlotAt R shift cutoff))
    (context : D B Γ (matrixContextAt (prefixContext R) input cutoff src dst))
    (order : D B Γ (lexicalPrefixOrder shift cutoff index))
    (slot : D B Γ (lexicalSlotAt index src ty)) :
    D B Γ (lexicalSlotAt (lexicalShiftIndex shift index input) dst ty) := by
  let v : Fin 5 → OTerm α := ![input,src,dst,index,ty]
  obtain ⟨d⟩ := elimination B α 5 Γ (lexicalPrefixSlotBody R shift cutoff) (fun i => emb (v i)) row
  rw [bodyWitness] at d
  obtain ⟨hs⟩ := andIntro context (andIntro order slot)
  exact ⟨Derivation.implicationElimination d hs⟩

theorem exact_PrefixSlotCutoffInduction (R : Program 2) (shift : Bool) (cutoff : OTerm α)
    (zeroRow : ∀ (β : Type) (Δ : List (Formula β)), D B Δ (lexicalPrefixSlotAt R shift z))
    (succRow : ∀ (β : Type) (Δ : List (Formula β)) (n : OTerm β),
      D B Δ (lexicalPrefixSlotAt R shift n) → D B Δ (lexicalPrefixSlotAt R shift (suc n))) :
    D B Γ (lexicalPrefixSlotAt R shift cutoff) := by
  let n : OTerm (α ⊕ Fin 1) := .var (.inr 0)
  let θ := lexicalPrefixSlotAt R shift n
  have hb : D B Γ (instantiate θ (emb z)) := by
    change D B Γ (instantiate (lexicalPrefixSlotAt R shift n) (emb z))
    rw [instantiate,bindEmbedding,rowSubst]
    simpa only [n,varBind] using zeroRow α Γ
  have hs : D B (θ :: Γ.map weaken) (successorInstance θ) := by
    change D B (θ :: Γ.map weaken) (successorInstance (lexicalPrefixSlotAt R shift n))
    rw [successorInstance,nextEmbedding,rowSubst]
    simpa only [n,nextTerm,FirstOrder.Language.Term.subst,Sum.elim_inr] using
      succRow (α ⊕ Fin 1) (θ :: Γ.map weaken) n ⟨Derivation.hypothesis List.mem_cons_self⟩
  obtain ⟨base⟩ := hb
  obtain ⟨step⟩ := hs
  have final := Derivation.universalElimination (emb cutoff) (natInduction θ base step)
  change Derivation B Γ (instantiate (lexicalPrefixSlotAt R shift n) (emb cutoff)) at final
  rw [instantiate,bindEmbedding,rowSubst] at final
  simpa only [n,varBind] using (Nonempty.intro final)

#print axioms prefixSlotRowRename
#print axioms exact_PrefixSlotRowIntro
#print axioms exact_PrefixSlotRowUse
#print axioms exact_PrefixSlotCutoffInduction

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalPrefixSlotScopeProofV1
