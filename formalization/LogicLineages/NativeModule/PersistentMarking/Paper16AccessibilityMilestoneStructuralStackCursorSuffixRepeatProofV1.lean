module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCursorSuffixTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCursorSuffixBindingProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCursorSuffixStepProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsBindingProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionClosureSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSourceIntroductionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalNumericIterationSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAdditionLawsProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof

/-! Native arithmetic iteration retains the exact checked frame suffix.
Frozen target SHA-256 `0ec205532218f93eb66092c148ee5afb1e29a98a9ca21f3318097575b609a5f8`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCursorSuffixRepeatProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalTagArithmeticSyntaxProof
  (emb eqn suc z sucRelabel zRelabel bindEmbedding bindTerm liftBind varBind nextTerm nextEmbedding)
open ID1Completion.InternalTagArithmeticSupportProof (symm natInduction)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalAdditionLawsProof (impSubst liftNext varNext)
open ID1Completion.InternalSourceIntroductionSyntaxProof (formulaRelabelAsSubst termRelabelAsSubst)
open ID1Completion.InternalRecursionClosureSyntaxProof (allBlockSubst liftedEmbedding)
open ID1Completion.InternalRecursionGraphSyntaxProof (witnessLift liftSubst)
open ID1Completion.InternalNumericIteration (repeatGraph repeatProgram)
open ID1Completion.InternalNumericIterationSyntaxProof (repeatSubst repeatRename)
open ID1Completion.InternalNumericIterationSupportProof (repeatZeroRecover repeatSuccRecover)
open ID1Completion.InternalClosedPrograms (allBlock)
open ID1Completion.InternalClosedProgramsBindingProof (actualFiniteUniversalIntroduction actualFiniteUniversalElimination)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof (oneRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackCursorTargetsV1 (cursorStep)
open Paper16AccessibilityMilestoneStructuralStackCursorSuffixBindingProofV1
  (exact_CursorSuffixSubst exact_CursorSuffixRename)
open Paper16AccessibilityMilestoneStructuralStackCursorSuffixStepProofV1 (exact_CursorStepSuffix)
open Paper16AccessibilityMilestoneStructuralStackCursorSuffixTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private def rowBody (scalar : Program 1) (dst initial n : OTerm α) : Formula (α ⊕ Fin 1) :=
  let out : OTerm (α ⊕ Fin 1) := .var (.inr 0)
  (repeatGraph cursorStep out (n.relabel Sum.inl) (initial.relabel Sum.inl)).imp
    (cursorSuffix scalar (dst.relabel Sum.inl) out)

private def row (scalar : Program 1) (dst initial n : OTerm α) : Formula α :=
  allBlock (rowBody scalar dst initial n)

private theorem rowSubst {β : Type} (scalar : Program 1) (dst initial n : OTerm α) (ts : α → OTerm β) :
    (row scalar dst initial n).subst (fun a => emb (ts a)) =
      row scalar (dst.subst ts) (initial.subst ts) (n.subst ts) := by
  unfold row rowBody
  rw [allBlockSubst,liftedEmbedding,impSubst]
  simp only [repeatSubst,exact_CursorSuffixSubst,liftSubst,Term.subst,Sum.elim_inr]

private theorem rowRename {β : Type} (scalar : Program 1) (dst initial n : OTerm α) (j : α → β) :
    (row scalar dst initial n).relabel j = row scalar (dst.relabel j) (initial.relabel j) (n.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (row scalar dst initial n).subst (fun a => emb (.var (j a))) = _
  rw [rowSubst]
  simp only [← termRelabelAsSubst]

private theorem rowWitness (scalar : Program 1) (dst initial depth out : OTerm α) :
    (rowBody scalar dst initial depth).subst
      (Sum.elim FirstOrder.Language.Term.var (fun _ : Fin 1 => emb out)) =
        (repeatGraph cursorStep out depth initial).imp (cursorSuffix scalar dst out) := by
  let terms : Fin 1 → OTerm α := fun _ => out
  have lifted : Sum.elim FirstOrder.Language.Term.var (fun i => emb (terms i)) =
      (fun a => emb (Sum.elim FirstOrder.Language.Term.var terms a)) := by
    funext a
    cases a <;> rfl
  change (rowBody scalar dst initial depth).subst (Sum.elim FirstOrder.Language.Term.var (fun i => emb (terms i))) = _
  rw [lifted]
  simp only [rowBody,impSubst,repeatSubst,exact_CursorSuffixSubst,witnessLift,Term.subst,Sum.elim_inr] <;> rfl

private theorem readRow (scalar : Program 1) (dst initial count out : OTerm α)
    (held : Nonempty (Derivation B Γ (row scalar dst initial count)))
    (step : Nonempty (Derivation B Γ (repeatGraph cursorStep out count initial))) :
    Nonempty (Derivation B Γ (cursorSuffix scalar dst out)) := by
  obtain ⟨ready⟩ := actualFiniteUniversalElimination B α 1 Γ (rowBody scalar dst initial count)
    (fun _ => emb out) held
  rw [rowWitness] at ready
  exact step.map (Derivation.implicationElimination ready)

private theorem retapeSuffix (scalar : Program 1) (dst first next : OTerm α)
    (same : Nonempty (Derivation B Γ (eqn first next)))
    (held : Nonempty (Derivation B Γ (cursorSuffix scalar dst first))) :
    Nonempty (Derivation B Γ (cursorSuffix scalar dst next)) := by
  let motive : Formula (α ⊕ Fin 1) := cursorSuffix scalar (dst.relabel Sum.inl) (.var (.inr 0))
  have substitute (value : OTerm α) : instantiate motive (emb value) = cursorSuffix scalar dst value := by
    simp only [motive,instantiate,bindEmbedding,exact_CursorSuffixSubst,liftBind,varBind]
  obtain ⟨e⟩ := same
  obtain ⟨proof⟩ := held
  have given : Derivation B Γ (instantiate motive (emb first)) := by rw [substitute]; exact proof
  have actual := Derivation.equalityElimination motive (emb first) (emb next) e given
  exact ⟨by simpa only [substitute] using actual⟩

private theorem startRow (scalar : Program 1) (dst initial : OTerm α)
    (held : Nonempty (Derivation B Γ (cursorSuffix scalar dst initial))) :
    Nonempty (Derivation B Γ (row scalar dst initial z)) := by
  apply actualFiniteUniversalIntroduction B α 1 Γ (rowBody scalar dst initial z)
  let β := α ⊕ Fin 1
  let lift : α → β := Sum.inl
  let out : OTerm β := .var (.inr 0)
  let ctx := dst.relabel lift
  let first := initial.relabel lift
  let f := repeatGraph cursorStep out z first
  let Δ := f :: Γ.map (fun p => p.relabel lift)
  have retains : ∀ a ∈ Γ, a.relabel lift ∈ Δ :=
    fun a h => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a,h,rfl⟩)
  have again := renameInto held lift Δ retains
  rw [exact_CursorSuffixRename] at again
  have start : Nonempty (Derivation B Δ f) := ⟨Derivation.hypothesis List.mem_cons_self⟩
  have same := repeatZeroRecover cursorStep out first start
  obtain ⟨result⟩ := retapeSuffix scalar ctx first out (same.map symm) again
  simpa only [rowBody,zRelabel] using (Nonempty.intro (Derivation.implicationIntroduction result))

private theorem runSuccessor (scalar : Program 1) (dst initial count out : OTerm α)
    (earlier : Nonempty (Derivation B Γ (row scalar dst initial count)))
    (step : Nonempty (Derivation B Γ (repeatGraph cursorStep out (suc count) initial))) :
    Nonempty (Derivation B Γ (cursorSuffix scalar dst out)) := by
  apply programCases (repeatProgram cursorStep) ![count,initial] _
  intro β j Δ mid keep firstRun
  simp only [binaryInputsRename] at firstRun
  have small := renameInto earlier j Δ keep
  rw [rowRename] at small
  have whole := renameInto step j Δ keep
  simp only [repeatRename,sucRelabel] at whole
  rw [exact_CursorSuffixRename]
  have next := repeatSuccRecover cursorStep (count.relabel j) mid (out.relabel j)
    (initial.relabel j) firstRun whole
  have tape : (Fin.cons mid Fin.elim0 : Fin 1 → OTerm β) = ![mid] := by
    funext k
    obtain rfl := Fin.eq_zero k
    rfl
  rw [tape] at next
  exact exact_CursorStepSuffix scalar B β Δ (dst.relabel j) mid (out.relabel j)
    (readRow scalar (dst.relabel j) (initial.relabel j) (count.relabel j) mid small firstRun) next

private theorem succRow (scalar : Program 1) (dst initial count : OTerm α)
    (held : Nonempty (Derivation B Γ (row scalar dst initial count))) :
    Nonempty (Derivation B Γ (row scalar dst initial (suc count))) := by
  apply actualFiniteUniversalIntroduction B α 1 Γ (rowBody scalar dst initial (suc count))
  let β := α ⊕ Fin 1
  let lift : α → β := Sum.inl
  let out : OTerm β := .var (.inr 0)
  let c := count.relabel lift
  let ctx := dst.relabel lift
  let first := initial.relabel lift
  let f := repeatGraph cursorStep out (suc c) first
  let Δ := f :: Γ.map (fun p => p.relabel lift)
  have retains : ∀ a ∈ Γ, a.relabel lift ∈ Δ :=
    fun a h => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a,h,rfl⟩)
  have again := renameInto held lift Δ retains
  rw [rowRename] at again
  have run : Nonempty (Derivation B Δ f) := ⟨Derivation.hypothesis List.mem_cons_self⟩
  obtain ⟨result⟩ := runSuccessor scalar ctx first c out again run
  simpa only [rowBody,sucRelabel] using (Nonempty.intro (Derivation.implicationIntroduction result))

private theorem allRows (scalar : Program 1) (dst initial count : OTerm α)
    (held : Nonempty (Derivation B Γ (cursorSuffix scalar dst initial))) :
    Nonempty (Derivation B Γ (row scalar dst initial count)) := by
  let d := dst.relabel (Sum.inl : α → α ⊕ Fin 1)
  let r := initial.relabel (Sum.inl : α → α ⊕ Fin 1)
  let n : OTerm (α ⊕ Fin 1) := .var (.inr 0)
  let motive : Formula (α ⊕ Fin 1) := row scalar d r n
  have specialize (v : OTerm α) : instantiate motive (emb v) = row scalar dst initial v := by
    simp only [motive,instantiate,bindEmbedding,rowSubst,d,r,n,liftBind,varBind]
  have next : successorInstance motive = row scalar d r (suc n) := by
    simp only [motive,successorInstance,nextEmbedding,rowSubst,d,r,n,liftNext,varNext]
  obtain ⟨first⟩ := startRow scalar dst initial held
  have base : Derivation B Γ (instantiate motive (emb z)) := by rw [specialize]; exact first
  have step : Derivation B (motive :: Γ.map weaken) (successorInstance motive) := by
    rw [next]
    exact Classical.choice (succRow scalar d r n ⟨Derivation.hypothesis List.mem_cons_self⟩)
  have all := Derivation.universalElimination (emb count) (natInduction motive base step)
  exact ⟨by simpa only [specialize] using all⟩

theorem exact_CursorRepeatSuffix : CursorRepeatSuffix := by
  intro scalar B α Γ dst initial count out held ran
  exact readRow scalar dst initial count out (allRows scalar dst initial count held) ran

#print axioms exact_CursorRepeatSuffix

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCursorSuffixRepeatProofV1
