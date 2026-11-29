module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusDispatchTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneVisibleFrontSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralFunctionGuardFieldsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalBoundedDescentNormalizerStepSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphChoiceProof

/-! Frozen target SHA-256 `4689d655e196cbdbb26d42596e3f167eb9d95c68c455d4827a83cbe78a998257`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusDispatchProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators
open SourceComputabilityFormulaSupportProof (numeral)
open ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch constantZero conjunction)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchElim successorBranchElim)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionRecover constantZeroValue)
open ID1Completion.InternalBetaTotalityProof (addHyp disjunctionElimination)
open ID1Completion.InternalBoundedDescentNormalizerStepSupportProof (conjunctionReject)
open ID1Completion.InternalControlGraphChoiceProof (excludedMiddle)
open ID1Completion.InternalControlGraphSupportProof (valueUnique)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSupportProof (sucNeZeroApply)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalLiteralBetaLeafProof (rawLambdaShape)
open NumberedWindowInternalLiteralFunctionGuardFieldsProof (guardChecks)
open NumberedWindowInternalLiteralLambdaFrameProof
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalSparseFieldCell (cellGood cellHead)
open NumberedWindowInternalSparsePathEnvelope (nodeGood)
open NumberedWindowInternalSparsePathEnvelopeTargets (z suc unary)
open NumberedWindowInternalSparseRawFunctionFrame (onRaw chosenFrame frameGood emitFrame termShape)
open NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof (onTape)
open Paper16AccessibilityMilestoneVisibleFrontSupportV2 (headerReject)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextCompleteTargetsV1 (lambdaAndFunctionFrames)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextDispatchTargetsV1 (ConstructorFrameKind)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextMemberFramesTargetsV1 (constructorFrameWith childFrameWith)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusDispatchTargetsV1
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFrameTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem byFormula (test goal : Formula α)
    (yes : D B (test :: Γ) goal) (no : D B (test.not :: Γ) goal) : D B Γ goal := by
  obtain ⟨y⟩ := yes
  obtain ⟨n⟩ := no
  exact ⟨disjunctionElimination (excludedMiddle test) (Derivation.implicationIntroduction y)
    (Derivation.implicationIntroduction n)⟩

private theorem nodeReject (tag arity : Nat) (i : Fin 3) (xs : Fin 3 → OTerm α)
    (h : D B Γ (bit (onRaw (nodeGood (literal 1 tag) arity) i) xs).not) :
    D B Γ (programGraph (onRaw (nodeGood (literal 1 tag) arity) i) z xs) := by
  let shape := nodeGood (literal 1 tag) arity
  let a := xs i
  let atNode := unary shape (suc z) a
  obtain ⟨no⟩ := h
  have raw : D B Γ atNode.not := by
    have selected : D B (atNode :: Γ) atNode := ⟨Derivation.hypothesis List.mem_cons_self⟩
    obtain ⟨p⟩ := onTape shape i (suc z) xs selected
    exact ⟨Derivation.implicationIntroduction (Derivation.implicationElimination (addHyp no atNode) p)⟩
  exact onTape shape i z xs (conjunctionReject cellGood _ ![a] raw)

private theorem branchCases (test before after : Program 3) (xs : Fin 3 → OTerm α)
    (o : OTerm α) (goal : Formula α)
    (reject : ∀ {Δ : List (Formula α)}, D B Δ (bit test xs).not →
      D B Δ (programGraph test z xs))
    (held : D B Γ (programGraph (branch test before after) (suc o) xs))
    (yes : ∀ Δ : List (Formula α), (∀ f ∈ Γ, f ∈ Δ) →
      D B Δ (bit test xs) → D B Δ (programGraph after (suc o) xs) → D B Δ goal)
    (no : ∀ Δ : List (Formula α), (∀ f ∈ Γ, f ∈ Δ) →
      D B Δ (programGraph before (suc o) xs) → D B Δ goal) : D B Γ goal := by
  let T := bit test xs
  apply byFormula T goal
  · have keep (f : Formula α) (hf : f ∈ Γ) : f ∈ T :: Γ := List.mem_cons_of_mem _ hf
    have testReport : D B (T :: Γ) T := ⟨Derivation.hypothesis List.mem_cons_self⟩
    exact yes (T :: Γ) keep testReport
      (successorBranchElim test before after (suc o) z xs testReport (held.map (Derivation.weakening keep)))
  · have keep (f : Formula α) (hf : f ∈ Γ) : f ∈ T.not :: Γ := List.mem_cons_of_mem _ hf
    have bad : D B (T.not :: Γ) T.not := ⟨Derivation.hypothesis List.mem_cons_self⟩
    exact no (T.not :: Γ) keep
      (zeroBranchElim test before after (suc o) xs (reject bad) (held.map (Derivation.weakening keep)))

private theorem positiveCase (p q yes : Program 3) (xs : Fin 3 → OTerm α) (o : OTerm α)
    (goal : Formula α)
    (held : D B Γ (programGraph (branch (conjunction p q) (constantZero 3) yes) (suc o) xs))
    (use : ∀ Δ : List (Formula α), (∀ f ∈ Γ, f ∈ Δ) →
      D B Δ (bit (conjunction p q) xs) → D B Δ (programGraph yes (suc o) xs) → D B Δ goal) : D B Γ goal := by
  apply branchCases (conjunction p q) (constantZero 3) yes xs o goal (conjunctionReject p q xs) held use
  intro Δ _ empty
  obtain ⟨eq⟩ := valueUnique (constantZero 3) (suc o) z xs empty (constantZeroValue xs)
  exact ⟨Derivation.explosion (sucNeZeroApply eq)⟩

private theorem chosen (focus : Program 3) (head arity slot : Nat) (kept : List Nat) (xs : Fin 3 → OTerm α)
    (o : OTerm α) (goal : Formula α)
    (held : D B Γ (programGraph (constructorFrameWith focus head arity slot kept) (suc o) xs))
    (use : ∀ Δ : List (Formula α), (∀ f ∈ Γ, f ∈ Δ) →
      D B Δ (bit (frameFields head arity kept) xs) →
      D B Δ (programGraph (childFrameWith focus slot) (suc o) xs) → D B Δ goal) : D B Γ goal := by
  exact positiveCase _ _ (childFrameWith focus slot) xs o goal held use

private theorem impossibleSource (t head arity : Nat) (xs : Fin 3 → OTerm α) (goal : Formula α)
    (distinct : t ≠ head) (atHead : D B Γ (unary cellHead (numeral t) (xs 0)))
    (shape : D B Γ (bit (onRaw (nodeGood (literal 1 head) arity) 0) xs)) : D B Γ goal := by
  have no := onTape (nodeGood (literal 1 head) arity) 0 z xs (headerReject t head arity distinct (xs 0) atHead)
  obtain ⟨eq⟩ := valueUnique (onRaw (nodeGood (literal 1 head) arity) 0) (suc z) z xs shape no
  exact ⟨Derivation.explosion (sucNeZeroApply eq)⟩

private theorem noLambdaFunction (head : Nat) (q w r o : OTerm α) (goal : Formula α)
    (kind : head = 4 ∨ head = 5) (atHead : D B Γ (unary cellHead (numeral head) q))
    (held : D B Γ (programGraph lambdaAndFunctionFrames (suc o) ![q,w,r])) : D B Γ goal := by
  let xs : Fin 3 → OTerm α := ![q,w,r]
  have notLam : head ≠ 2 := by rcases kind with rfl | rfl <;> decide
  have notAux : head ≠ 6 := by rcases kind with rfl | rfl <;> decide
  apply branchCases lambdaWitnessTest chosenFrame chosenLambdaFrame xs o goal (nodeReject 1 1 1 xs) held
  · intro Δ keep1 _ emit
    apply positiveCase (onRaw rawLambdaShape 0) (conjunction (onRaw rawLambdaShape 2) (NumberedWindowInternalSparseRawFunctionFrame.sameSlot 0))
      emitLambdaFrame xs o goal emit
    intro Ω keep2 framed _
    obtain ⟨square⟩ := conjunctionRecover _ _ xs framed
    exact impossibleSource head 2 2 xs goal notLam
      (atHead.map (Derivation.weakening (fun f hf => keep2 _ (keep1 f hf))))
      ⟨Derivation.conjunctionLeft square⟩
  · intro Δ keep1 emit
    apply positiveCase _ _ emitFrame xs o goal emit
    intro Ω keep2 framed _
    have ready := guardChecks xs framed
    exact impossibleSource head 6 4 xs goal notAux
      (atHead.map (Derivation.weakening (fun f hf => keep2 _ (keep1 f hf)))) ready.source

theorem exact_OpenContextFocusDispatch : OpenContextFocusDispatch := by
  intro focus B α Γ head q w r o goal hkind atHead held use
  let xs : Fin 3 → OTerm α := ![q,w,r]
  let ordinary := constructorFrameWith focus 4 2 1 [0]
  let base := constructorFrameWith focus 5 5 3 [0,1,2,4]
  let extras := constructorFrameWith focus 5 5 4 [0,1,2,3]
  let last := branch (frameWitness 4) lambdaAndFunctionFrames extras
  let rest := branch (frameWitness 3) last base
  apply branchCases (frameWitness 2) rest ordinary xs o goal (nodeReject 2 2 1 xs) held
  · intro Δ stay witness output
    apply chosen focus 4 2 1 [0] xs o goal output
    intro Θ keep guard emit
    exact use 2 4 2 1 [0] Θ (Or.inl rfl) (fun f h => keep _ (stay f h))
      (witness.map (Derivation.weakening keep)) guard emit
  · intro Δ stay more
    apply branchCases (frameWitness 3) last base xs o goal (nodeReject 3 2 1 xs) more
    · intro Θ keep1 witness output
      apply chosen focus 5 5 3 [0,1,2,4] xs o goal output
      intro Ω keep2 guard emit
      exact use 3 5 5 3 [0,1,2,4] Ω (Or.inr (Or.inl rfl))
        (fun f h => keep2 _ (keep1 _ (stay f h))) (witness.map (Derivation.weakening keep2)) guard emit
    · intro Θ keep1 endReport
      apply branchCases (frameWitness 4) lambdaAndFunctionFrames extras xs o goal (nodeReject 4 2 1 xs) endReport
      · intro Ω keep2 witness output
        apply chosen focus 5 5 4 [0,1,2,3] xs o goal output
        intro Δ' keep3 guard emit
        exact use 4 5 5 4 [0,1,2,3] Δ' (Or.inr (Or.inr rfl))
          (fun f h => keep3 _ (keep2 _ (keep1 _ (stay f h)))) (witness.map (Derivation.weakening keep3)) guard emit
      · intro Ω keep2 wrong
        exact noLambdaFunction head q w r o goal hkind
          (atHead.map (Derivation.weakening (fun f h => keep2 _ (keep1 _ (stay f h))))) wrong

#print axioms exact_OpenContextFocusDispatch

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusDispatchProofV1
