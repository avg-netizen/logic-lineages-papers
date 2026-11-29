module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatRawTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsGuardedForwardProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatRawOpenProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch conjunction)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchElim successorBranchElim)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionAccept conjunctionRecover)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeProof (optionGraphCases)
open Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelTargetsV2 (rawRootAt)
open Paper16AccessibilityMilestoneConstructorRuleRowsGuardedForwardProofV1 (checkedRootGate scopedRawForward)
open Paper16AccessibilityMilestoneConstructorRuleRowsScopedLabelTargetsV1 (scopedLabelTest)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatRawTargetsV1
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andL andR)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

theorem exact_StatRawOpen : StatRawOpen := by
  intro cv tv test raw B α Γ xs
  let scope := scopedLabelTest cv tv
  let trigger := rawRootAt 4 1
  let gate := branch trigger (literal 5 1) test
  let guarded := conjunction raw gate
  constructor
  · intro held
    constructor
    · apply optionGraphCases scope xs (programGraph raw (suc z) xs)
      · intro β j Δ keep zero
        simp only [programRename,zRelabel,sucRelabel]
        have moved := renameInto held j Δ keep
        simp only [programRename,zRelabel,sucRelabel] at moved
        exact zeroBranchElim scope raw guarded (suc z) (fun k => (xs k).relabel j) zero moved
      · intro β j Δ pred keep positive
        simp only [programRename,zRelabel,sucRelabel]
        have moved := renameInto held j Δ keep
        simp only [programRename,zRelabel,sucRelabel] at moved
        let ys := fun k => (xs k).relabel j
        have result := successorBranchElim scope raw guarded (suc z) pred ys positive moved
        exact andL (conjunctionRecover raw gate ys result)
    · intro active rooted
      have guardedReport := successorBranchElim scope raw guarded (suc z) z xs active held
      have good := andR (conjunctionRecover raw gate xs guardedReport)
      exact successorBranchElim trigger (literal 5 1) test (suc z) z xs rooted good
  · intro old branchReport
    apply scopedRawForward scope raw guarded xs old
    exact conjunctionAccept raw gate xs old (checkedRootGate trigger test xs branchReport)

#print axioms exact_StatRawOpen

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatRawOpenProofV1
