module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsScopedLabelTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchProgramControlProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceCalibrationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationStepPeelEvaluationSupportProof

/-! Projection, introduction away from the two selected coordinates, and
executable calibration of the actual arity-five guarded wrapper. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsScopedLabelProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch conjunction)
open ID1Completion.InternalAcceptanceBranchProof
  (zeroBranchIntro zeroBranchElim successorBranchIntro successorBranchElim)
open ID1Completion.InternalAcceptanceCalibrationProof (evalBranch)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionAccept conjunctionRecover)
open ID1Completion.InternalApplicationStepPeelEvaluationSupportProof (conjunctionEvaluation)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open LogicLineages.ComputabilityKnowledge GorbowPRProgram List.Vector
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeDispatchProgramControlProof (literalEvaluation)
open NumberedWindowInternalFreshProbeProof (optionGraphCases)
open NumberedWindowInternalSparsePathAdvanceTargets (packedRaw)
open Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelTargetsV2
open Paper16AccessibilityMilestoneConstructorRuleRowsScopedLabelTargetsV1
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andL)

attribute [local irreducible] programGraph

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem atTape (p : Program 1) (j : Fin 5) (xs : Fin 5 → OTerm α)
    (h : Nonempty (Derivation B Γ (programGraph p (suc z) ![xs j]))) :
    Nonempty (Derivation B Γ (programGraph (.composition p ![.projection j]) (suc z) xs)) := by
  apply compositionValue p ![.projection j] (suc z) xs ![xs j] h
  intro k
  obtain rfl := Fin.eq_zero k
  exact projectionValue j xs

theorem exact_ScopedLabelRawOpen : ScopedLabelRawOpen := by
  intro cv tv i L slot types Q raw B α Γ ctx ty q w r
  dsimp only
  intro held
  let xs : Fin 5 → OTerm α := ![ctx,ty,q,w,r]
  let scope := scopedLabelTest cv tv
  let mark := branch (rawRootAt 0 1) (literal 5 1) (atCanonicalEndpoints L (canonicalMark i slot types Q))
  let lower := branch (rawRootAt 1 0) (literal 5 1) (atCanonicalEndpoints L (canonicalLower i slot types Q))
  let guarded := guardLabelRaw i L slot types Q raw
  constructor
  · apply optionGraphCases scope xs (programGraph raw (suc z) xs)
    · intro β j Δ keep zero
      simp only [programRename,sucRelabel,zRelabel]
      have selected := renameInto held j Δ keep
      simp only [programRename,sucRelabel,zRelabel] at selected
      exact zeroBranchElim scope raw guarded (suc z) (fun k => (xs k).relabel j) zero selected
    · intro β j Δ k keep positive
      simp only [programRename,sucRelabel,zRelabel]
      have selected := renameInto held j Δ keep
      simp only [programRename,sucRelabel,zRelabel] at selected
      have guarded' := successorBranchElim scope raw guarded (suc z) k
        (fun k => (xs k).relabel j) positive selected
      exact andL (conjunctionRecover raw (conjunction mark lower) (fun k => (xs k).relabel j) guarded')
  · intro context result
    have accepted : Nonempty (Derivation B Γ (programGraph scope (suc z) xs)) :=
      conjunctionAccept (.composition cv ![.projection 0]) (.composition tv ![.projection 1]) xs
        (atTape cv 0 xs context) (atTape tv 1 xs result)
    exact successorBranchElim scope raw guarded (suc z) z xs accepted held

theorem exact_ScopedLabelRawAwayFromRules : ScopedLabelRawAwayFromRules := by
  intro cv tv i L slot types Q raw B α Γ xs held noMark noLower
  let scope := scopedLabelTest cv tv
  let m := atCanonicalEndpoints L (canonicalMark i slot types Q)
  let l := atCanonicalEndpoints L (canonicalLower i slot types Q)
  let bm := branch (rawRootAt 0 1) (literal 5 1) m
  let bl := branch (rawRootAt 1 0) (literal 5 1) l
  have mark := zeroBranchIntro (rawRootAt 0 1) (literal 5 1) m (suc z) xs noMark (literalGraph 1 xs)
  have lower := zeroBranchIntro (rawRootAt 1 0) (literal 5 1) l (suc z) xs noLower (literalGraph 1 xs)
  have checked := conjunctionAccept raw (conjunction bm bl) xs held (conjunctionAccept bm bl xs mark lower)
  let guarded := guardLabelRaw i L slot types Q raw
  apply optionGraphCases scope xs
  · intro β j Δ keep zero
    simp only [programRename,sucRelabel,zRelabel]
    have raw' := renameInto held j Δ keep
    simp only [programRename,sucRelabel,zRelabel] at raw'
    exact zeroBranchIntro scope raw guarded (suc z) (fun k => (xs k).relabel j) zero raw'
  · intro β j Δ k keep positive
    simp only [programRename,sucRelabel,zRelabel]
    have checks := renameInto checked j Δ keep
    simp only [programRename,sucRelabel,zRelabel] at checks
    exact successorBranchIntro scope raw guarded (suc z) k (fun k => (xs k).relabel j) positive checks

private theorem gatedValue (p q : Program 5) (xs : List.Vector Nat 5)
    (success : evaluate p xs ≠ 0 → evaluate q xs = 1) :
    evaluate (branch p (literal 5 1) q) xs = 1 := by
  rw [evalBranch,literalEvaluation]
  split
  · rfl
  · exact success ‹_›

theorem exact_ScopedLabelRawCalibration : ScopedLabelRawCalibration := by
  intro entries s cv tv i L slot types Q raw fit test ctx ty q w r
  let xs : List.Vector Nat 5 := ctx ::ᵥ ty ::ᵥ q ::ᵥ w ::ᵥ r ::ᵥ nil
  have prior := fit ctx ty q w r
  change evaluate raw xs = _ at prior
  change evaluate (scopedLabelRaw cv tv i L slot types Q raw) xs = _
  rw [scopedLabelRaw,evalBranch]
  by_cases valid : evaluate (scopedLabelTest cv tv) xs = 0
  · rw [if_pos valid]
    exact prior
  · rw [if_neg valid,guardLabelRaw,conjunctionEvaluation]
    cases success : packedRaw entries s ctx ty q w r with
    | false => simp [success] at prior ⊢; simp [prior]
    | true =>
      obtain ⟨mark,lower⟩ := test ctx ty q w r success valid
      have m := gatedValue (rawRootAt 0 1)
        (atCanonicalEndpoints L (canonicalMark i slot types Q)) xs mark
      have l := gatedValue (rawRootAt 1 0)
        (atCanonicalEndpoints L (canonicalLower i slot types Q)) xs lower
      rw [conjunctionEvaluation,m,l]
      simp [success] at prior ⊢
      simp [prior]

#print axioms exact_ScopedLabelRawOpen
#print axioms exact_ScopedLabelRawAwayFromRules
#print axioms exact_ScopedLabelRawCalibration

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsScopedLabelProofV1
