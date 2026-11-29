module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalNeutralFactsSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalFiniteBlocksSubstitutionProof

/-! Internal coordinate laws for the frozen order-(L) selections.
Target SHA-256: 6a71b762d52237cbcb903c27da645f36a6a51c142e2729d01998baf51ce1ca2e. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open ID1Completion.InternalCalculus
open ID1Completion.InternalAcceptance (branch constantZero)
open ID1Completion.InternalAcceptanceBranchProof
  (zeroBranchIntro successorBranchIntro zeroBranchElim successorBranchElim)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalAcceptanceSupportProof (programCases compositionRecover)
open ID1Completion.InternalControlGraph (programGraph)
open ID1Completion.InternalControlGraphSupportProof
  (compositionValue projectionValue programRename valueUnique)
open ID1Completion.InternalFiniteBlocksSubstitutionProof (renameIdentity)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.SourcePresentation (sourceBody)
open ID1Completion.InternalLessThan (ltTest)
open ID1Completion.InternalLessThanProof (lessOfAcceptance)
open ID1Completion.InternalLessThanSupportProof (acceptOfLess)
open ID1Completion.InternalOriginalOrderProof (orderCases)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalQuotientComparisonProof (equalToNext)
open ID1Completion.InternalAdditionLawsProof (add)
open ID1Completion.InternalTagArithmeticSupportProof
  (addSucc refl trans symm sucNeZeroApply)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z eqn sucRelabel zRelabel)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalCoverSelectedValidityTargets (header headerAt)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeParsedEmitter (rawLeast)
open NumberedWindowInternalFreshProbeProof (optionGraphCases)
open NumberedWindowInternalNeutralFactsTargets (atom)
open NumberedWindowInternalNeutralFactsSyntaxProof (atomRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (inputsRename makeUnary)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2

attribute [local irreducible] programGraph

variable {body : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem twoRename {β : Type} (n x : OTerm α) (j : α → β) :
    (fun i => ((![n, x] : Fin 2 → OTerm α) i).relabel j) = ![n.relabel j, x.relabel j] := by
  funext i
  refine Fin.cases ?_ (Fin.cases ?_ (fun k => Fin.elim0 k)) i <;> rfl

private theorem onAddressValue (p : Program 1) (n x v : OTerm α)
    (h : Nonempty (Derivation body Γ (programGraph p v ![x]))) :
    Nonempty (Derivation body Γ (programGraph (onAddress p) v ![n, x])) := by
  apply compositionValue p (fun _ : Fin 1 => .projection 1) v ![n, x] ![x] h
  intro i
  obtain rfl := Fin.eq_zero i
  exact projectionValue 1 ![n, x]

private theorem finiteCoordinates (n x k : OTerm α)
    (v : Nonempty (Derivation body Γ (programGraph finiteLabelValue k ![x]))) :
    ∀ i : Fin 2, Nonempty (Derivation body Γ
      (programGraph ((![onAddress finiteLabelValue, .projection 0] : Fin 2 → Program 2) i)
        ((![k, n] : Fin 2 → OTerm α) i) ![n, x])) := by
  intro i
  refine Fin.cases ?_ (Fin.cases ?_ (fun k => Fin.elim0 k)) i
  · exact onAddressValue finiteLabelValue n x k v
  · exact projectionValue 0 ![n, x]

private theorem rankDispatchCases (rows : List (Nat × Nat)) (x : OTerm α) (goal : Formula α)
    (use : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (r : Nat),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) → r < rankBound rows →
      Nonempty (Derivation body Δ (programGraph (rankDispatch rows) (numeral r) ![x.relabel j])) →
      Nonempty (Derivation body Δ (goal.relabel j))) :
    Nonempty (Derivation body Γ goal) := by
  induction rows generalizing α with
  | nil =>
    have h := use α id Γ 0 (by intro f hf; simpa only [renameIdentity] using hf)
      (Nat.zero_lt_succ 0) (by
        simp only [Term.relabel_id]
        exact literalGraph 0 ![x])
    simpa only [renameIdentity] using h
  | cons row rest ih =>
    obtain ⟨code, rank⟩ := row
    apply optionGraphCases (rankQuery code) ![x] goal
    · intro β j Δ keep rejected
      rw [inputsRename] at rejected
      apply ih (x.relabel j) (goal.relabel j)
      intro γ l Ω r retain small value
      have keep' : ∀ f ∈ Γ, f.relabel (l ∘ j) ∈ Ω := by
        intro f hf
        simpa only [formulaRelabelComposition] using retain _ (keep f hf)
      have rejected' := renameInto rejected l Ω retain
      simp only [programRename, zRelabel, inputsRename] at rejected'
      have chosen := zeroBranchIntro (rankQuery code) (rankDispatch rest) (literal 1 rank)
        (numeral r) ![(x.relabel j).relabel l] rejected' value
      have large : r < rankBound ((code, rank) :: rest) :=
        Nat.lt_of_lt_of_le small (Nat.le_max_right (rank + 1) (rankBound rest))
      have answer := use γ (l ∘ j) Ω r keep' large
        (by simpa only [rankDispatch, Term.relabel_relabel] using chosen)
      simpa only [formulaRelabelComposition] using answer
    · intro β j Δ k keep accepted
      rw [inputsRename] at accepted
      apply use β j Δ rank keep
      · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self rank)
          (Nat.le_max_left (rank + 1) (rankBound rest))
      · exact successorBranchIntro (rankQuery code) (rankDispatch rest) (literal 1 rank)
          (numeral rank) k ![x.relabel j] accepted (literalGraph rank ![x.relabel j])

theorem exact_HeadFromHeader : HeadFromHeader := by
  intro body α Γ x k tag arity valid raw h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at valid
  rcases valid with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have ordinary := makeUnary (header 4 2) rawLeast (suc z) x k h raw
    apply optionGraphCases numberedHeader ![x] (atom constructorHead x)
    · intro β j Δ keep rejected
      rw [inputsRename] at rejected
      have ordinary' := renameInto ordinary j Δ keep
      simp only [NumberedWindowInternalSparsePathEnvelopeTargets.unary, programRename,
        sucRelabel, zRelabel, inputsRename] at ordinary'
      rw [atomRename]
      exact zeroBranchIntro numberedHeader ordinaryHeader (literal 1 1) (suc z) ![x.relabel j]
        rejected ordinary'
    · intro β j Δ u _ numbered
      rw [inputsRename] at numbered
      rw [atomRename]
      exact successorBranchIntro numberedHeader ordinaryHeader (literal 1 1) (suc z) u
        ![x.relabel j] numbered (literalGraph 1 ![x.relabel j])
  · have numbered := makeUnary (header 5 5) rawLeast (suc z) x k h raw
    exact successorBranchIntro numberedHeader ordinaryHeader (literal 1 1) (suc z) z ![x]
      numbered (literalGraph 1 ![x])

private theorem finiteAtZero (x : OTerm α)
    (held : Nonempty (Derivation body Γ (programGraph constructorLabel (suc z) ![z, x]))) :
    Nonempty (Derivation body Γ (⊥ : Formula α)) := by
  apply optionGraphCases numberedHeader ![x] (⊥ : Formula α)
  · intro β j Δ keep rejected
    rw [inputsRename] at rejected
    have held' := renameInto held j Δ keep
    simp only [programRename, sucRelabel, zRelabel, twoRename] at held'
    let ys : Fin 2 → OTerm β := ![z, x.relabel j]
    have rejected' := onAddressValue numberedHeader z (x.relabel j) z rejected
    have bad := zeroBranchElim (onAddress numberedHeader) (constantZero 2) finiteLabelTest
      (suc z) ys rejected' held'
    obtain ⟨e⟩ := valueUnique (constantZero 2) (suc z) z ys bad (constantZeroValue ys)
    exact ⟨sucNeZeroApply e⟩
  · intro β j Δ i keep numbered
    rw [inputsRename] at numbered
    have held' := renameInto held j Δ keep
    simp only [programRename, sucRelabel, zRelabel, twoRename] at held'
    have shown := successorBranchElim (onAddress numberedHeader) (constantZero 2) finiteLabelTest
      (suc z) i ![z, x.relabel j] (onAddressValue numberedHeader z (x.relabel j) (suc i) numbered)
      held'
    apply programCases finiteLabelValue ![x.relabel j] (⊥ : Formula β)
    intro γ l Ω k retain value
    rw [inputsRename] at value
    have shown' := renameInto shown l Ω retain
    simp only [programRename, sucRelabel, zRelabel, twoRename] at shown'
    have accepted := compositionRecover ltTest ![onAddress finiteLabelValue, .projection 0]
      (suc z) ![z, (x.relabel j).relabel l] ![k, z] shown'
      (finiteCoordinates z ((x.relabel j).relabel l) k value)
    have lt := lessOfAcceptance k z accepted
    apply orderCases Ω k z (⊥ : Formula γ) lt
    intro δ m Ξ w _ ⟨he⟩
    simp only [zRelabel] at he
    change Derivation body Ξ (eqn (add (k.relabel m) (suc w)) z) at he
    exact ⟨sucNeZeroApply (trans (symm (addSucc (k.relabel m) w)) he)⟩

theorem exact_ConstructorRankLabelRows : ConstructorRankLabelRows := by
  intro S K W A P Q head rank label omega c
  constructor
  · intro α Γ x goal _ _ next
    apply rankDispatchCases (rankTable S K) x goal
    intro β j Δ r keep small value
    obtain ⟨step⟩ := next r small
    have original := Derivation.implicationIntroduction step
    have carried := renameInto ⟨original⟩ j Δ keep
    change Nonempty (Derivation (sourceBody A.presentation c) Δ (((rankIs Q r x).relabel j).imp (goal.relabel j))) at carried
    rw [Paper16AccessibilityMilestoneConstructorInductionSyntaxV2.rankIsRename] at carried
    have hv : Nonempty (Derivation (sourceBody A.presentation c) Δ (rankIs Q r (x.relabel j))) := by
      simpa only [rankIs, rank, headRank] using value
    obtain ⟨branch⟩ := carried
    obtain ⟨dv⟩ := hv
    exact ⟨Derivation.implicationElimination branch dv⟩
  · intro α Γ x goal _ isHead ordinary finite
    have known : Nonempty (Derivation (sourceBody A.presentation c) Γ (atom constructorHead x)) := by
      simpa only [head] using isHead
    apply optionGraphCases numberedHeader ![x] goal
    · intro β j Δ keep rejected
      rw [inputsRename] at rejected
      have known' := renameInto known j Δ keep
      rw [atomRename] at known'
      have h := zeroBranchElim numberedHeader ordinaryHeader (literal 1 1)
        (suc z) ![x.relabel j] rejected known'
      obtain ⟨response⟩ := ordinary
      have step := Derivation.implicationIntroduction response
      have moved := renameInto ⟨step⟩ j Δ keep
      change Nonempty (Derivation (sourceBody A.presentation c) Δ (((atom Q.omega x).relabel j).imp (goal.relabel j))) at moved
      rw [atomRename, omega] at moved
      obtain ⟨used⟩ := moved
      obtain ⟨dh⟩ := h
      exact ⟨Derivation.implicationElimination used dh⟩
    · intro β j Δ u keep numbered
      rw [inputsRename] at numbered
      apply programCases finiteLabelValue ![x.relabel j] (goal.relabel j)
      intro γ l Ω k retain value
      rw [inputsRename] at value
      have numbered' := renameInto numbered l Ω retain
      simp only [programRename, sucRelabel, inputsRename] at numbered'
      let y := (x.relabel j).relabel l
      have self : Nonempty (Derivation (sourceBody A.presentation c) Ω (programGraph ltTest (suc z) ![k, suc k])) :=
        acceptOfLess k (suc k) ⟨equalToNext (refl k)⟩
      have tested : Nonempty (Derivation (sourceBody A.presentation c) Ω (programGraph finiteLabelTest (suc z) ![suc k, y])) :=
        compositionValue ltTest ![onAddress finiteLabelValue, .projection 0]
          (suc z) ![suc k, y] ![k, suc k] self (finiteCoordinates (suc k) y k value)
      have success := successorBranchIntro (onAddress numberedHeader) (constantZero 2)
        finiteLabelTest (suc z) (u.relabel l) ![suc k, y]
        (onAddressValue numberedHeader (suc k) y (suc (u.relabel l)) numbered') tested
      have keep' (f : Formula α) (hf : f ∈ Γ) : f.relabel (l ∘ j) ∈ Ω := by
        simpa only [formulaRelabelComposition] using retain _ (keep f hf)
      have answer := finite γ (l ∘ j) Ω k keep'
        (by simpa only [labelBelow, label, constructorLabel, y, Term.relabel_relabel] using success)
      simpa only [formulaRelabelComposition] using answer
  · intro α Γ x held
    apply finiteAtZero x
    simpa only [labelBelow, label] using held

#print axioms exact_HeadFromHeader
#print axioms exact_ConstructorRankLabelRows

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesProofV1
