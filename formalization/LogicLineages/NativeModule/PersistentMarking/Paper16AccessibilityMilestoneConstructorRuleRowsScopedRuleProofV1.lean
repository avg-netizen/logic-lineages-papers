module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsScopedRuleTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchControlChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchProgramControlProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicApplicationShapeObjectEmitterProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestPredecessorProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceCalibrationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationStepPeelEvaluationSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsScopedRuleProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch conjunction)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchElim successorBranchElim zeroBranchIntro successorBranchIntro)
open ID1Completion.InternalAcceptanceCalibrationProof (evalBranch)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionRecover conjunctionAccept)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalApplicationStepPeelEvaluationSupportProof (conjunctionEvaluation)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue programRename)
open ID1Completion.InternalEqualityTestPredecessorProof (predecessorSuccessor)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z zRelabel sucRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram List.Vector
open NumberedWindowInternalAtomicApplicationShape (addressEmitter)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalAtomicApplicationShapeObjectEmitterProof (addressGraph)
open NumberedWindowInternalFreshProbeDispatchControlChecks (exact_DispatchControlAST)
open NumberedWindowInternalFreshProbeDispatchProgram (afterPredecessor predOne literal)
open NumberedWindowInternalFreshProbeDispatchProgramControlProof (literalEvaluation)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalFreshProbeProof (optionGraphCases)
open NumberedWindowInternalSparsePathAdvanceTargets (packedRaw)
open Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelTargetsV2
  (rawRootAt endpointAddress atCanonicalEndpoints)
open Paper16AccessibilityMilestoneConstructorRuleRowsScopedLabelTargetsV1 (scopedLabelTest)
open Paper16AccessibilityMilestoneConstructorRuleRowsScopedRuleTargetsV1
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andL andR)

attribute [local irreducible] programGraph

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem atTape (p : Program 1) (j : Fin 5) (xs : Fin 5 → OTerm α)
    (h : Nonempty (Derivation B Γ (programGraph p (suc z) ![xs j]))) :
    Nonempty (Derivation B Γ (programGraph (.composition p ![.projection j]) (suc z) xs)) := by
  apply compositionValue p ![.projection j] (suc z) xs ![xs j] h
  intro k
  obtain rfl := Fin.eq_zero k
  exact projectionValue j xs

private theorem makeLeastAddress (L : Program 3) (side : Fin 5) (xs : Fin 5 → OTerm α) (k : OTerm α)
    (h : Nonempty (Derivation B Γ (programGraph L (suc k) ![xs 0,xs 1,xs side]))) :
    Nonempty (Derivation B Γ (programGraph (endpointAddress L side) (addressTerm (xs 0) (xs 1) k) xs)) := by
  let selected : Program 5 := .composition L ![.projection 0,.projection 1,.projection side]
  have run : Nonempty (Derivation B Γ (programGraph selected (suc k) xs)) := by
    apply compositionValue L ![.projection 0,.projection 1,.projection side]
      (suc k) xs ![xs 0,xs 1,xs side] h
    intro j
    exact Fin.cases (projectionValue 0 xs)
      (Fin.cases (projectionValue 1 xs) (Fin.cases (projectionValue side xs) (fun i => Fin.elim0 i))) j
  have pred : Nonempty (Derivation B Γ (programGraph predOne k ![suc k])) := by
    rw [exact_DispatchControlAST.2.2.1]
    exact predecessorSuccessor k
  have value : Nonempty (Derivation B Γ (programGraph (afterPredecessor selected) k xs)) := by
    unfold afterPredecessor
    apply compositionValue predOne _ k xs ![suc k] pred
    intro j
    obtain rfl := Fin.eq_zero j
    exact run
  apply compositionValue addressEmitter ![.projection 0,.projection 1,afterPredecessor selected]
    (addressTerm (xs 0) (xs 1) k) xs ![xs 0,xs 1,k] (addressGraph (xs 0) (xs 1) k)
  intro j
  exact Fin.cases (projectionValue 0 xs)
    (Fin.cases (projectionValue 1 xs) (Fin.cases value (fun i => Fin.elim0 i))) j

theorem exact_ScopedRuleRawOpen : ScopedRuleRawOpen := by
  intro cv tv L test tag arity raw B α Γ ctx ty q w r src dst
  dsimp only
  intro held
  let xs : Fin 5 → OTerm α := ![ctx,ty,q,w,r]
  let scope := scopedLabelTest cv tv
  let check := ruleGate L test tag arity
  let guarded := conjunction raw check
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
      exact andL (conjunctionRecover raw check (fun k => (xs k).relabel j) guarded')
  · intro context result before after rule
    have scopeAccepts : Nonempty (Derivation B Γ (programGraph scope (suc z) xs)) :=
      conjunctionAccept (.composition cv ![.projection 0]) (.composition tv ![.projection 1]) xs
        (atTape cv 0 xs context) (atTape tv 1 xs result)
    have guarded' := successorBranchElim scope raw guarded (suc z) z xs scopeAccepts held
    have condition := andR (conjunctionRecover raw check xs guarded')
    have tested := successorBranchElim (rawRootAt tag arity) (literal 5 1)
      (atCanonicalEndpoints L test) (suc z) z xs rule condition
    apply compositionRecover test ![endpointAddress L 4,endpointAddress L 2] (suc z) xs
      ![addressTerm ctx ty dst,addressTerm ctx ty src] tested
    intro j
    exact Fin.cases (makeLeastAddress L 4 xs dst after)
      (Fin.cases (makeLeastAddress L 2 xs src before) (fun i => Fin.elim0 i)) j

theorem exact_ScopedRuleRawAway : ScopedRuleRawAway := by
  intro cv tv L test tag arity raw B α Γ xs held no
  let scope := scopedLabelTest cv tv
  let guard := conjunction raw (ruleGate L test tag arity)
  have skipped := zeroBranchIntro (rawRootAt tag arity) (literal 5 1)
    (atCanonicalEndpoints L test) (suc z) xs no (literalGraph 1 xs)
  have installed := conjunctionAccept raw (ruleGate L test tag arity) xs held skipped
  apply optionGraphCases scope xs
  · intro β j Δ keep zero
    simp only [programRename,sucRelabel,zRelabel]
    have raw' := renameInto held j Δ keep
    simp only [programRename,sucRelabel,zRelabel] at raw'
    exact zeroBranchIntro scope raw guard (suc z) (fun k => (xs k).relabel j) zero raw'
  · intro β j Δ k keep positive
    simp only [programRename,sucRelabel,zRelabel]
    have checks := renameInto installed j Δ keep
    simp only [programRename,sucRelabel,zRelabel] at checks
    exact successorBranchIntro scope raw guard (suc z) k (fun m => (xs m).relabel j) positive checks

theorem exact_ScopedRuleRawCalibration : ScopedRuleRawCalibration := by
  intro entries s cv tv L test tag arity raw fit good ctx ty q w r
  let xs : List.Vector Nat 5 := ctx ::ᵥ ty ::ᵥ q ::ᵥ w ::ᵥ r ::ᵥ nil
  have old := fit ctx ty q w r
  change evaluate raw xs = _ at old
  change evaluate (scopedRuleRaw cv tv L test tag arity raw) xs = _
  rw [scopedRuleRaw,evalBranch]
  by_cases scope : evaluate (scopedLabelTest cv tv) xs = 0
  · rw [if_pos scope]
    exact old
  · rw [if_neg scope,conjunctionEvaluation]
    cases rawAccepts : packedRaw entries s ctx ty q w r with
    | false => simp [rawAccepts] at old ⊢; simp [old]
    | true =>
      have rule : evaluate (ruleGate L test tag arity) xs = 1 := by
        rw [ruleGate,evalBranch,literalEvaluation]
        split
        · rfl
        · exact good ctx ty q w r rawAccepts scope ‹_›
      simp [rawAccepts] at old ⊢
      simp [old,rule]

#print axioms exact_ScopedRuleRawOpen
#print axioms exact_ScopedRuleRawAway
#print axioms exact_ScopedRuleRawCalibration

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsScopedRuleProofV1
