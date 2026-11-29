module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCursorTypedCasesTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCursorTypingProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCursorTypingScopeProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalBetaTotalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalFiniteBlocksProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalNumericIterationSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

/-! Exact branch reports from the original type-preserving cursor computation.
Frozen target SHA-256 `72391a68f50ffd2ae1d2e75c3fc9490fdc76f68844653203879ddf1883452786`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCursorTypedCasesProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalBetaTotalityProof (disjunctionElimination)
open ID1Completion.InternalControlGraphSupportProof (outputTransport programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalFiniteBlocks (block)
open ID1Completion.InternalFiniteBlocksProof (actualFiniteExistentialElimination)
open ID1Completion.InternalNumericIteration (repeatProgram repeatGraph)
open ID1Completion.InternalNumericIterationSyntaxProof (repeatRename)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCoverLexicalSlotTargets (slotCheck)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename tripleInputsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof (oneRename)
open Paper16AccessibilityMilestoneStructuralStackTypedFrameTargetsV2 (typedFrameEntry)
open Paper16AccessibilityMilestoneStructuralStackCursorTargetsV1 (cursorStep)
open Paper16AccessibilityMilestoneStructuralStackCursorTypingTargetsV2
open Paper16AccessibilityMilestoneStructuralStackCursorTypingScopeProofV1 (D exact_CursorTypingAt)
open Paper16AccessibilityMilestoneStructuralStackCursorTypingProofV1 (exact_OpenCursorTyping)
open Paper16AccessibilityMilestoneStructuralStackCursorTypedCasesTargetsV1

attribute [local irreducible] programGraph

theorem exact_CursorTypedCases : CursorTypedCases := by
  intro scalar B α Γ index src dst entries ty goal checked slot empty matched
  apply programCases (repeatProgram cursorStep) ![index,rawCons entries z] goal
  intro β j Δ state keep ran
  let d := dst.relabel j
  let t := ty.relabel j
  let e := entries.relabel j
  let i := index.relabel j
  simp only [binaryInputsRename,rawConsRename,zRelabel] at ran
  have fr := renameInto checked j Δ keep
  simp only [programRename,oneRename,Paper16AccessibilityMilestoneStructuralStackFrameTargetsV1.frameTerm,
    rawConsRename,sucRelabel,zRelabel] at fr
  have source := renameInto slot j Δ keep
  simp only [programRename,tripleInputsRename,sucRelabel,zRelabel] at source
  obtain ⟨f⟩ := fr
  obtain ⟨s⟩ := source
  obtain ⟨r⟩ := ran
  obtain ⟨recurrence⟩ := exact_CursorTypingAt scalar i (src.relabel j) d e t state
    (exact_OpenCursorTyping scalar B β Δ i)
  have result := Derivation.implicationElimination recurrence
    (.conjunctionIntroduction f (.conjunctionIntroduction s r))
  let Z := cursorExhaustedBody d t state
  let S := cursorMatchedBody scalar d t state
  have atNil : D B (block Z :: Δ) (goal.relabel j) := by
    let k : β → β ⊕ Fin 1 := Sum.inl
    let Ξ := Z :: (block Z :: Δ).map (fun p => p.relabel k)
    let x : OTerm (β ⊕ Fin 1) := .var (.inr 0)
    apply actualFiniteExistentialElimination B β 1 (block Z :: Δ) Z (goal.relabel j)
      ⟨.hypothesis List.mem_cons_self⟩
    have stay (p : Formula β) (hp : p ∈ Δ) : p.relabel k ∈ Ξ :=
      List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p,List.mem_cons_of_mem _ hp,rfl⟩)
    let m := k ∘ j
    have retain (p : Formula α) (hp : p ∈ Γ) : p.relabel m ∈ Ξ := by
      rw [← formulaRelabelComposition]
      exact stay (p.relabel j) (keep p hp)
    let info : Derivation B Ξ Z := .hypothesis List.mem_cons_self
    have trace := renameInto (Nonempty.intro r) k Ξ stay
    simp only [programRename,binaryInputsRename,rawConsRename,zRelabel,Term.relabel_relabel] at trace
    have run : D B Ξ (repeatGraph cursorStep (rawCons z x) (index.relabel m) (rawCons (entries.relabel m) z)) :=
      outputTransport (repeatProgram cursorStep) (state.relabel k) (rawCons z x)
        ![index.relabel m,rawCons (entries.relabel m) z] ⟨.conjunctionLeft info⟩ trace
    have selected : D B Ξ (programGraph slotCheck (suc z) ![x,d.relabel k,t.relabel k]) :=
      ⟨.conjunctionRight info⟩
    rw [formulaRelabelComposition]
    exact empty (β ⊕ Fin 1) m Ξ x retain run
      (by simpa only [m,d,t,Term.relabel_relabel] using selected)
  have atHit : D B (block S :: Δ) (goal.relabel j) := by
    let k : β → β ⊕ Fin 3 := Sum.inl
    let Ξ := S :: (block S :: Δ).map (fun p => p.relabel k)
    let v : Fin 3 → OTerm (β ⊕ Fin 3) := fun i => .var (.inr i)
    apply actualFiniteExistentialElimination B β 3 (block S :: Δ) S (goal.relabel j)
      ⟨.hypothesis List.mem_cons_self⟩
    have stay (p : Formula β) (hp : p ∈ Δ) : p.relabel k ∈ Ξ :=
      List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p,List.mem_cons_of_mem _ hp,rfl⟩)
    let m := k ∘ j
    have retain (p : Formula α) (hp : p ∈ Γ) : p.relabel m ∈ Ξ := by
      rw [← formulaRelabelComposition]
      exact stay (p.relabel j) (keep p hp)
    let info : Derivation B Ξ S := .hypothesis List.mem_cons_self
    let shape := rawCons (rawCons (rawCons (t.relabel k) (v 0)) (v 1)) z
    let next := rawCons (rawCons (rawCons (ty.relabel m) (v 0)) (v 1)) z
    have physical : D B Ξ (ID1Completion.InternalTagArithmeticSyntaxProof.eqn (state.relabel k) shape) :=
      ⟨.conjunctionLeft info⟩
    have cell : D B Ξ (programGraph (typedFrameEntry scalar) (suc z)
        ![rawCons (t.relabel k) (v 0),suc (v 2),d.relabel k]) :=
      ⟨.conjunctionLeft (.conjunctionRight info)⟩
    have trace := renameInto (Nonempty.intro r) k Ξ stay
    simp only [programRename,binaryInputsRename,rawConsRename,zRelabel,Term.relabel_relabel] at trace
    have run : D B Ξ (repeatGraph cursorStep next (index.relabel m) (rawCons (entries.relabel m) z)) :=
      outputTransport (repeatProgram cursorStep) (state.relabel k) next
        ![index.relabel m,rawCons (entries.relabel m) z]
        (by simpa only [next,shape,m,t,Term.relabel_relabel] using physical) trace
    rw [formulaRelabelComposition]
    exact matched (β ⊕ Fin 3) m Ξ (v 0) (v 1) (v 2) retain run
      (by simpa only [m,d,t,Term.relabel_relabel] using cell)
      ⟨.conjunctionRight (.conjunctionRight info)⟩
  obtain ⟨n⟩ := atNil
  obtain ⟨p⟩ := atHit
  exact ⟨disjunctionElimination result (.implicationIntroduction n) (.implicationIntroduction p)⟩

#print axioms exact_CursorTypedCases

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCursorTypedCasesProofV1
