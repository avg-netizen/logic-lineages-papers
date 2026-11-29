module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleClassMotiveSyntaxProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRoundWindowMotiveProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePassWindowSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsBindingProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAdditionLawsProof

/-! Syntax for physical fuel induction of a fixed arbitrary formula motive.
Frozen final target0a2220adf54ceb3dcfdceaddfee423ba01699e43d04cdca0f05c59d5c40bb4a3. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleClassMotiveRoundSyntaxProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (emb bindTerm suc z)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalSourceIntroductionSyntaxProof (formulaRelabelAsSubst termRelabelAsSubst formulaSubstRelabel)
open ID1Completion.InternalTermSubstitutionSyntaxProof (formulaSubstComposition onTermSubst)
open ID1Completion.InternalRecursionClosureSyntaxProof (allBlockSubst liftedEmbedding conjunctionSubst)
open ID1Completion.InternalRecursionGraphSyntaxProof (liftSubst witnessLift)
open ID1Completion.InternalAdditionLawsProof (impSubst)
open ID1Completion.InternalBinderTransportProof (actualRelabelSubstitution)
open ID1Completion.InternalBinderTransportSyntaxProof (formulaSubstVar)
open ID1Completion.InternalClosedPrograms (allBlock)
open ID1Completion.InternalClosedProgramsBindingProof (elimination)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparseRoundWindowMotiveProof (roundSubst)
open NumberedWindowInternalSparsePassWindowSyntaxProof (memberSubst)
open NumberedWindowInternalSparseOpenRoundsTargets (roundGraph)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open Paper16AccessibilityMilestoneCommonTupleClassMotiveTargetsV1
open Paper16AccessibilityMilestoneCommonTupleClassMotiveSyntaxProofV1

variable {α : Type}

def freeLift {α β : Type} (n : Nat) (ts : α → OTerm β) : α ⊕ Fin n → OTerm (β ⊕ Fin n) :=
  Sum.elim (fun a => (ts a).relabel Sum.inl) (fun i => .var (.inr i))

theorem motiveSubstLift {β : Type} (θ : Formula (α ⊕ Fin 1)) (n : Nat) (ts : α → OTerm β) :
    motiveSubst (motiveRename θ (Sum.inl : α → α ⊕ Fin n)) (freeLift n ts) =
      motiveRename (motiveSubst θ ts) (Sum.inl : β → β ⊕ Fin n) := by
  unfold motiveSubst motiveRename
  rw [actualRelabelSubstitution,formulaSubstRelabel]
  congr 1
  funext a
  cases a with
  | inl a =>
    simp only [Function.comp_apply,Sum.map_inl,Sum.elim_inl,freeLift,
      ← ID1Completion.InternalBinderTransportSyntaxProof.onTermRelabel,Term.relabel_relabel]
    rfl
  | inr i => rfl

theorem motiveRenameBlock (θ : Formula (α ⊕ Fin 1)) (n : Nat) (v : Fin n → OTerm α) :
    motiveSubst (motiveRename θ (Sum.inl : α → α ⊕ Fin n)) (Sum.elim Term.var v) = θ := by
  unfold motiveSubst motiveRename
  rw [actualRelabelSubstitution]
  have same : ((fun a => emb (Sum.elim
      (fun x => ((Sum.elim Term.var v) x).relabel Sum.inl)
      (fun i : Fin 1 => (.var (.inr i) : OTerm (α ⊕ Fin 1))) a)) ∘
      Sum.map (Sum.inl : α → α ⊕ Fin n) id) = Term.var := by
    funext a
    cases a <;> rfl
  rw [same,formulaSubstVar]

def fuelRow {α : Type} (E : Program 4) (θ : Formula (α ⊕ Fin 1))
    (fuel vertices ctx ty seed : OTerm α) (v : Fin 2 → OTerm α) : Formula α :=
  (roundGraph E (v 0) fuel vertices ctx ty seed ⊓ memberGraph (v 0) (v 1)).imp (motiveAt θ (v 1))

def fuelMatrix {α : Type} (E : Program 4) (θ : Formula (α ⊕ Fin 1))
    (fuel vertices ctx ty seed : OTerm α) : Formula (α ⊕ Fin 2) :=
  fuelRow E (motiveRename θ Sum.inl) (fuel.relabel Sum.inl) (vertices.relabel Sum.inl)
    (ctx.relabel Sum.inl) (ty.relabel Sum.inl) (seed.relabel Sum.inl) (fun i => .var (.inr i))

def fuelAt {α : Type} (E : Program 4) (θ : Formula (α ⊕ Fin 1))
    (fuel vertices ctx ty seed : OTerm α) : Formula α :=
  allBlock (fuelMatrix E θ fuel vertices ctx ty seed)

private theorem rowSubst {β : Type} (E : Program 4) (θ : Formula (α ⊕ Fin 1))
    (fuel vertices ctx ty seed : OTerm α) (v : Fin 2 → OTerm α) (ts : α → OTerm β) :
    (fuelRow E θ fuel vertices ctx ty seed v).subst (fun a => emb (ts a)) =
      fuelRow E (motiveSubst θ ts) (fuel.subst ts) (vertices.subst ts) (ctx.subst ts)
        (ty.subst ts) (seed.subst ts) (fun i => (v i).subst ts) := by
  simp only [fuelRow,impSubst,conjunctionSubst,roundSubst,memberSubst,motiveAtSubst]

theorem fuelAtSubst {β : Type} (E : Program 4) (θ : Formula (α ⊕ Fin 1))
    (fuel vertices ctx ty seed : OTerm α) (ts : α → OTerm β) :
    (fuelAt E θ fuel vertices ctx ty seed).subst (fun a => emb (ts a)) =
      fuelAt E (motiveSubst θ ts) (fuel.subst ts) (vertices.subst ts)
        (ctx.subst ts) (ty.subst ts) (seed.subst ts) := by
  unfold fuelAt fuelMatrix
  rw [allBlockSubst,liftedEmbedding,rowSubst]
  rw [show Sum.elim (fun a => (ts a).relabel Sum.inl)
    (fun i : Fin 2 => (.var (.inr i) : OTerm (β ⊕ Fin 2))) = freeLift 2 ts from rfl]
  rw [motiveSubstLift]
  simp only [freeLift,liftSubst,Term.subst,Sum.elim_inr]

theorem fuelAtRename {β : Type} (E : Program 4) (θ : Formula (α ⊕ Fin 1))
    (fuel vertices ctx ty seed : OTerm α) (j : α → β) :
    (fuelAt E θ fuel vertices ctx ty seed).relabel j =
      fuelAt E (motiveRename θ j) (fuel.relabel j) (vertices.relabel j)
        (ctx.relabel j) (ty.relabel j) (seed.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (fuelAt E θ fuel vertices ctx ty seed).subst (fun a => emb (.var (j a))) = _
  rw [fuelAtSubst,motiveSubstRename]
  simp only [← termRelabelAsSubst]

private theorem matrixWitness (E : Program 4) (θ : Formula (α ⊕ Fin 1))
    (fuel vertices ctx ty seed out chosen : OTerm α) :
    (fuelMatrix E θ fuel vertices ctx ty seed).subst
      (Sum.elim Term.var (fun i => emb ((![out,chosen] : Fin 2 → OTerm α) i))) =
      fuelRow E θ fuel vertices ctx ty seed ![out,chosen] := by
  have he : Sum.elim Term.var (fun i => emb ((![out,chosen] : Fin 2 → OTerm α) i)) =
      (fun a => emb (Sum.elim Term.var (![out,chosen] : Fin 2 → OTerm α) a)) := by
    funext a
    cases a <;> rfl
  rw [he]
  simp only [fuelMatrix,rowSubst,motiveRenameBlock,witnessLift,Term.subst,Sum.elim_inr]

theorem fuelApply {B : Positive (Fin 1)} {Γ : List (Formula α)} (E : Program 4)
    (θ : Formula (α ⊕ Fin 1)) (fuel vertices ctx ty seed out chosen : OTerm α)
    (held : D B Γ (fuelAt E θ fuel vertices ctx ty seed))
    (round : D B Γ (roundGraph E out fuel vertices ctx ty seed))
    (member : D B Γ (memberGraph out chosen)) : D B Γ (motiveAt θ chosen) := by
  obtain ⟨all⟩ := elimination B α 2 Γ (fuelMatrix E θ fuel vertices ctx ty seed)
    (fun i => emb ((![out,chosen] : Fin 2 → OTerm α) i)) held
  rw [matrixWitness] at all
  exact ⟨Derivation.implicationElimination all
    (Derivation.conjunctionIntroduction (Classical.choice round) (Classical.choice member))⟩

#print axioms fuelAtSubst
#print axioms fuelApply
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleClassMotiveRoundSyntaxProofV1
