module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFallbackHeadersTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicFallbackDecoderProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralFunctionGuardFieldsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLambdaFallbackOpenProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenCellProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.GuardedSourceSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalBoundedDescentNormalizerStepSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalQuotientComparisonProof

/-! Frozen target SHA-256 1bbdc83fcc1d8acd99d8f63471dcf76b88cad58827bb8dbc911fb967f58d8e1a. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFallbackHeadersProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open ID1Completion.InternalAcceptance (branch conjunction constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchElim successorBranchElim)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionRecover constantZeroValue)
open ID1Completion.InternalBetaTotalityProof (addHyp disjunctionElimination)
open ID1Completion.InternalBoundedDescentNormalizerStepSupportProof (conjunctionReject)
open ID1Completion.InternalControlGraphChoiceProof (excludedMiddle)
open ID1Completion.InternalControlGraphSupportProof (headTransport valueUnique programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalQuotientComparisonProof (orLeft orRight)
open ID1Completion.InternalTagArithmeticSupportProof (symm sucNeZeroApply)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeProof (optionGraphCases)
open NumberedWindowInternalLiteralAtomicFallbackDecoderProof (exact_OpenAtomicFallbackUnderlying)
open NumberedWindowInternalLiteralAtomicTickNumericProof (atomicFallback)
open NumberedWindowInternalLiteralAuxFallback (sourceIsAux auxiliaryFallback)
open NumberedWindowInternalLiteralBetaLeafProof (rawLambdaShape)
open NumberedWindowInternalLiteralBoundedFallback (fallback)
open NumberedWindowInternalLiteralFunctionGuardFieldsProof (guardChecks nodeAtCases)
open NumberedWindowInternalLiteralLambdaFallbackOpenProof (exact_OpenClippedLambdaFallbackCall)
open NumberedWindowInternalLiteralLambdaFrameProof
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalSparseFieldCell (cellGood cellHead cellTail)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparsePathEnvelope (nodeGood exactBody applyUnary)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody unaryRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparseRawFunctionFrame (chosenFrame frameGood emitFrame onRaw termShape witnessShape sameSlot)
open NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof (onTape)
open NumberedWindowInternalSparseRawTick (tagFiveTest)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextCompleteTargetsV1 (lambdaAndFunctionFrames)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFrameTargetsV1 (frameWitness frameFields fixedSlots)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextMemberFramesTargetsV1 (constructorFrameWith childFrameWith)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFocusTargetsV1 (typedFocus)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFramesTargetsV1 (typedConstructorFrames)
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headOther headTest)
open Paper16AccessibilityMilestoneWrappedJoinedFallbackHeadersTargetsV1
open SourceComputabilityFormulaSupportProof (numeral)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem byFormula (test goal : Formula α)
    (yes : D B (test :: Γ) goal) (no : D B (test.not :: Γ) goal) : D B Γ goal := by
  obtain ⟨y⟩ := yes
  obtain ⟨n⟩ := no
  exact ⟨disjunctionElimination (excludedMiddle test) (Derivation.implicationIntroduction y)
    (Derivation.implicationIntroduction n)⟩

private theorem zeroImpossible (xs : Fin 3 → OTerm α) (n : OTerm α) (goal : Formula α)
    (held : D B Γ (programGraph (constantZero 3) (suc n) xs)) : D B Γ goal := by
  obtain ⟨eq⟩ := valueUnique (constantZero 3) (suc n) z xs held (constantZeroValue xs)
  exact ⟨Derivation.explosion (sucNeZeroApply eq)⟩

private theorem nodeReject (tag arity : Nat) (index : Fin 3) (xs : Fin 3 → OTerm α)
    (held : D B Γ (bit (onRaw (nodeGood (literal 1 tag) arity) index) xs).not) :
    D B Γ (programGraph (onRaw (nodeGood (literal 1 tag) arity) index) z xs) := by
  let shape := nodeGood (literal 1 tag) arity
  let q := xs index
  let test := unary shape (suc z) q
  obtain ⟨bad⟩ := held
  have no : D B Γ test.not := by
    have marked : D B (test :: Γ) test := ⟨Derivation.hypothesis List.mem_cons_self⟩
    obtain ⟨positive⟩ := onTape shape index (suc z) xs marked
    exact ⟨Derivation.implicationIntroduction (Derivation.implicationElimination (addHyp bad test) positive)⟩
  exact onTape shape index z xs (conjunctionReject cellGood _ ![q] no)

private theorem splitPositiveBranch (test zero positive : Program 3) (xs : Fin 3 → OTerm α)
    (n : OTerm α) (goal : Formula α)
    (reject : ∀ {Δ : List (Formula α)}, D B Δ (bit test xs).not → D B Δ (programGraph test z xs))
    (held : D B Γ (programGraph (branch test zero positive) (suc n) xs))
    (yes : ∀ Δ : List (Formula α), (∀ f ∈ Γ, f ∈ Δ) →
      D B Δ (programGraph positive (suc n) xs) → D B Δ goal)
    (no : ∀ Δ : List (Formula α), (∀ f ∈ Γ, f ∈ Δ) →
      D B Δ (programGraph test z xs) → D B Δ (programGraph zero (suc n) xs) → D B Δ goal) :
    D B Γ goal := by
  let P := bit test xs
  apply byFormula P goal
  · have keep (f : Formula α) (h : f ∈ Γ) : f ∈ P :: Γ := List.mem_cons_of_mem _ h
    have pass : D B (P :: Γ) P := ⟨Derivation.hypothesis List.mem_cons_self⟩
    exact yes _ keep (successorBranchElim test zero positive (suc n) z xs pass (held.map (Derivation.weakening keep)))
  · have keep (f : Formula α) (h : f ∈ Γ) : f ∈ P.not :: Γ := List.mem_cons_of_mem _ h
    have bad : D B (P.not :: Γ) (bit test xs).not := ⟨Derivation.hypothesis List.mem_cons_self⟩
    have fail := reject bad
    exact no _ keep fail (zeroBranchElim test zero positive (suc n) xs fail (held.map (Derivation.weakening keep)))

private theorem forcedConjunction (p q yes : Program 3) (xs : Fin 3 → OTerm α) (n : OTerm α)
    (held : D B Γ (programGraph (branch (conjunction p q) (constantZero 3) yes) (suc n) xs)) :
    D B Γ (bit (conjunction p q) xs) := by
  let cond := bit (conjunction p q) xs
  apply byFormula cond cond
  · exact ⟨Derivation.hypothesis List.mem_cons_self⟩
  · have no : D B (cond.not :: Γ) (bit (conjunction p q) xs).not :=
      ⟨Derivation.hypothesis List.mem_cons_self⟩
    have miss := conjunctionReject p q xs no
    exact zeroImpossible xs n cond (zeroBranchElim (conjunction p q) (constantZero 3) yes
      (suc n) xs miss (held.map (Derivation.weakening (fun _ h => List.mem_cons_of_mem _ h))))

private theorem headFromNode (tag arity : Nat) (xs : Fin 3 → OTerm α)
    (held : D B Γ (bit (onRaw (nodeGood (literal 1 tag) arity) 0) xs)) :
    D B Γ (unary cellHead (numeral tag) (xs 0)) := by
  apply nodeAtCases tag arity 0 xs (unary cellHead (numeral tag) (xs 0)) held
  intro β j Δ fields _ _ seen _
  let node := rawCons (numeral tag) (packedBody fields)
  obtain ⟨cell⟩ := canonicalCell (body := B) (Γ := Δ) (numeral tag) (packedBody fields)
  have code : D B Δ (unary cellHead (numeral tag) node) :=
    ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight cell)⟩
  rw [unaryRename,numeralRename]
  exact headTransport cellHead (numeral tag) node ((xs 0).relabel j) ![] (seen.map symm) code

private theorem constructorHeader (focus : Program 3) (tag arity slot : Nat) (kept : List Nat)
    (xs : Fin 3 → OTerm α) (n : OTerm α)
    (held : D B Γ (programGraph (constructorFrameWith focus tag arity slot kept) (suc n) xs)) :
    D B Γ (unary cellHead (numeral tag) (xs 0)) := by
  let shape := nodeGood (literal 1 tag) arity
  let left := onRaw shape 0
  let rest := conjunction (onRaw shape 2) (fixedSlots kept)
  have checked := forcedConjunction left rest (childFrameWith focus slot) xs n held
  obtain ⟨seen⟩ := conjunctionRecover left rest xs checked
  exact headFromNode tag arity xs ⟨Derivation.conjunctionLeft seen⟩

theorem exact_OpenChosenFrameSourceAux : OpenChosenFrameSourceAux := by
  intro B α Γ q w r n held
  let xs : Fin 3 → OTerm α := ![q,w,r]
  have checked : D B Γ (bit frameGood xs) :=
    forcedConjunction (onRaw witnessShape 1)
      (conjunction (onRaw termShape 0)
        (conjunction (onRaw termShape 2) (conjunction (sameSlot 0) (conjunction (sameSlot 1) (sameSlot 3)))))
      emitFrame xs n held
  exact (guardChecks xs checked).source

theorem exact_OpenTypedConstructorFallbackHeader : OpenTypedConstructorFallbackHeader := by
  intro Ann B α Γ q w r n noAux noLambda held
  let xs : Fin 3 → OTerm α := ![q,w,r]
  let focus := typedFocus Ann
  let ord := constructorFrameWith focus 4 2 1 [0]
  let base := constructorFrameWith focus 5 5 3 [0,1,2,4]
  let extras := constructorFrameWith focus 5 5 4 [0,1,2,3]
  let tail := branch (frameWitness 4) lambdaAndFunctionFrames extras
  let rest := branch (frameWitness 3) tail base
  let goal := unary cellHead (numeral 4) q ⊔ unary cellHead (numeral 5) q
  apply splitPositiveBranch (frameWitness 2) rest ord xs n goal (nodeReject 2 2 1 xs) held
  · intro Δ _ checked
    exact (constructorHeader focus 4 2 1 [0] xs n checked).map orLeft
  · intro Δ keep _ next
    apply splitPositiveBranch (frameWitness 3) tail base xs n goal (nodeReject 3 2 1 xs) next
    · intro Ω _ checked
      exact (constructorHeader focus 5 5 3 [0,1,2,4] xs n checked).map orRight
    · intro Ω stay _ last
      apply splitPositiveBranch (frameWitness 4) lambdaAndFunctionFrames extras xs n goal (nodeReject 4 2 1 xs) last
      · intro Ξ _ checked
        exact (constructorHeader focus 5 5 4 [0,1,2,3] xs n checked).map orRight
      · intro Ξ retain _ bypass
        have all (p : Formula α) (hp : p ∈ Γ) : p ∈ Ξ := retain p (stay p (keep p hp))
        have chosen := zeroBranchElim lambdaWitnessTest chosenFrame chosenLambdaFrame (suc n) xs
          (noLambda.map (Derivation.weakening all)) bypass
        have aux := exact_OpenChosenFrameSourceAux B α Ξ q w r n chosen
        obtain ⟨bad⟩ := valueUnique sourceIsAux (suc z) z xs aux (noAux.map (Derivation.weakening all))
        exact ⟨Derivation.explosion (sucNeZeroApply bad)⟩

private theorem keepZeroSide (test real : Program 3) (q w r n : OTerm α)
    (held : D B Γ (programGraph (branch test real (constantZero 3)) (suc n) ![q,w,r])) :
    D B Γ (programGraph real (suc n) ![q,w,r]) := by
  apply optionGraphCases test (![q,w,r] : Fin 3 → OTerm α) _
  · intro β j Δ keep rejected
    simp only [programRename,tripleInputsRename,sucRelabel]
    simp only [tripleInputsRename] at rejected
    have row := renameInto held j Δ keep
    simp only [programRename,tripleInputsRename,sucRelabel] at row
    exact zeroBranchElim test real (constantZero 3) _ _ rejected row
  · intro β j Δ count keep passed
    simp only [programRename,tripleInputsRename,sucRelabel]
    simp only [tripleInputsRename] at passed
    have row := renameInto held j Δ keep
    simp only [programRename,tripleInputsRename,sucRelabel] at row
    exact zeroImpossible _ _ _
      (successorBranchElim test real (constantZero 3) (suc (n.relabel j)) count _ passed row)

theorem exact_OpenFullTypedFallbackHeaders : OpenFullTypedFallbackHeaders := by
  intro Ann B α Γ q w r n held
  let xs : Fin 3 → OTerm α := ![q,w,r]
  let ctor := typedConstructorFrames Ann
  let front := headOther ctor
  let tail := lambdaFallback front
  let old := fallback tail
  let lambdaRows := otherLambdaCases front
  let auxRows := branch tagFiveTest (constantZero 3) chosenFrame
  let goal := programGraph chosenFrame (suc n) xs ⊔ (unary cellHead (numeral 2) q ⊔
    (unary cellHead (numeral 4) q ⊔ unary cellHead (numeral 5) q))
  apply splitPositiveBranch sourceIsAux (atomicFallback old) auxRows xs n goal (nodeReject 6 4 0 xs) held
  · intro Δ _ aux
    apply splitPositiveBranch tagFiveTest (constantZero 3) chosenFrame xs n goal (nodeReject 5 1 1 xs) aux
    · intro Ω _ chosen
      exact chosen.map orLeft
    · intro Ω _ _ zero
      exact zeroImpossible xs n goal zero
  · intro Δ _ notAux atomic
    have after := exact_OpenAtomicFallbackUnderlying old q w r n atomic
    have actual := exact_OpenClippedLambdaFallbackCall front q w r n after
    apply splitPositiveBranch lambdaWitnessTest lambdaRows chosenLambdaFrame xs n goal
      (nodeReject 1 1 1 xs) actual
    · intro Ω _ lambda
      have shape := forcedConjunction (onRaw rawLambdaShape 0)
        (conjunction (onRaw rawLambdaShape 2) (sameSlot 0)) emitLambdaFrame xs n lambda
      obtain ⟨all⟩ := conjunctionRecover (onRaw rawLambdaShape 0)
        (conjunction (onRaw rawLambdaShape 2) (sameSlot 0)) xs shape
      exact (headFromNode 2 2 xs ⟨Derivation.conjunctionLeft all⟩).map (fun x => orRight (orLeft x))
    · intro Ω keep notLambda callback
      have other := keepZeroSide lambdaHeadTest front q w r n callback
      have constructorCall := keepZeroSide (headTest 1) ctor q w r n other
      exact (exact_OpenTypedConstructorFallbackHeader Ann B α Ω q w r n
        (notAux.map (Derivation.weakening keep)) notLambda constructorCall).map (fun x => orRight (orRight x))

#print axioms exact_OpenChosenFrameSourceAux
#print axioms exact_OpenTypedConstructorFallbackHeader
#print axioms exact_OpenFullTypedFallbackHeaders

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFallbackHeadersProofV1
