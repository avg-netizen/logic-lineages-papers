module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsGuardedForwardTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsGuardedForwardProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch conjunction)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchIntro successorBranchIntro)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionAccept)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeProof (optionGraphCases)
open Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelTargetsV2
  (rawRootAt atCanonicalEndpoints canonicalMark canonicalLower guardLabelRaw)
open Paper16AccessibilityMilestoneConstructorRuleRowsCopyReductTargetsV1 (canonicalCopy)
open Paper16AccessibilityMilestoneConstructorRuleRowsGuardedForwardTargetsV1
open Paper16AccessibilityMilestoneConstructorRuleRowsInstalledCopyTargetsV1 (guardedHeadRules)
open Paper16AccessibilityMilestoneConstructorRuleRowsScopedLabelTargetsV1 (scopedLabelRaw scopedLabelTest)
open Paper16AccessibilityMilestoneConstructorRuleRowsScopedRuleTargetsV1 (scopedRuleRaw ruleGate)

attribute [local irreducible] programGraph

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

theorem checkedRootGate (trigger test : Program 5) (xs : Fin 5 → OTerm α)
    (check : RawGuardBranch B Γ trigger test xs) :
    Nonempty (Derivation B Γ (programGraph (branch trigger (literal 5 1) test) (suc z) xs)) := by
  obtain absent | ⟨root,passed⟩ := check
  · exact zeroBranchIntro trigger (literal 5 1) test (suc z) xs absent (literalGraph 1 xs)
  · exact successorBranchIntro trigger (literal 5 1) test (suc z) z xs root passed

theorem scopedRawForward (scope raw guarded : Program 5) (xs : Fin 5 → OTerm α)
    (old : Nonempty (Derivation B Γ (programGraph raw (suc z) xs)))
    (checked : Nonempty (Derivation B Γ (programGraph guarded (suc z) xs))) :
    Nonempty (Derivation B Γ (programGraph (branch scope raw guarded) (suc z) xs)) := by
  apply optionGraphCases scope xs
  · intro β j Δ keep zero
    simp only [programRename,sucRelabel,zRelabel]
    have selected := renameInto old j Δ keep
    simp only [programRename,sucRelabel,zRelabel] at selected
    exact zeroBranchIntro scope raw guarded (suc z) (fun k => (xs k).relabel j) zero selected
  · intro β j Δ k keep positive
    simp only [programRename,sucRelabel,zRelabel]
    have selected := renameInto checked j Δ keep
    simp only [programRename,sucRelabel,zRelabel] at selected
    exact successorBranchIntro scope raw guarded (suc z) k (fun m => (xs m).relabel j) positive selected

theorem exact_GuardedHeadRulesForward : GuardedHeadRulesForward := by
  intro cv tv i L slot types Q raw B α Γ xs old mark lower copy
  let scope := scopedLabelTest cv tv
  let copyTest := canonicalCopy i slot types Q
  let inner := scopedRuleRaw cv tv L copyTest 3 0 raw
  have copyCheck := checkedRootGate (rawRootAt 3 0) (atCanonicalEndpoints L copyTest) xs copy
  have inside : Nonempty (Derivation B Γ (programGraph inner (suc z) xs)) :=
    scopedRawForward scope raw (conjunction raw (ruleGate L copyTest 3 0)) xs old
      (conjunctionAccept raw (ruleGate L copyTest 3 0) xs old copyCheck)
  let markTest := atCanonicalEndpoints L (canonicalMark i slot types Q)
  let lowerTest := atCanonicalEndpoints L (canonicalLower i slot types Q)
  let markBranch := branch (rawRootAt 0 1) (literal 5 1) markTest
  let lowerBranch := branch (rawRootAt 1 0) (literal 5 1) lowerTest
  have markCheck := checkedRootGate (rawRootAt 0 1) markTest xs mark
  have lowerCheck := checkedRootGate (rawRootAt 1 0) lowerTest xs lower
  have gates := conjunctionAccept markBranch lowerBranch xs markCheck lowerCheck
  exact scopedRawForward scope inner (guardLabelRaw i L slot types Q inner) xs inside
    (conjunctionAccept inner (conjunction markBranch lowerBranch) xs inside gates)

#print axioms checkedRootGate
#print axioms scopedRawForward
#print axioms exact_GuardedHeadRulesForward

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsGuardedForwardProofV1
