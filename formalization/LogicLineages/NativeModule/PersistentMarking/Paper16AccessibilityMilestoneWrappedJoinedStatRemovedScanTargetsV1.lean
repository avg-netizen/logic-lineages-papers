module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCopyGuardTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverCartesianFoldOriginTargets
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanTargets

/-! The strict removed-to-added Stat search preserves the selected raw
occurrence and its own exact directed predicate report. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatRemovedScanTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch constantZero)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalLessThan (ltTest)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram List.Vector
open LogicLineages.ComputabilityKnowledge.GorbowVerifierNormalization (normalize)
open NumberedMultisetNumeric (numbersNumber)
open NumberedWindowInternalCoverCartesianFoldTargets (flatMap)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open Paper16AccessibilityMilestoneConstructorRuleRowsCopyGuardTargetsV1 (failedCopy allCopyRelations)

/-- Every matching removed occurrence emits a literal singleton. -/
def statRemovalBlock (p : Program 2) : Program 2 :=
  branch (normalize p) (constantZero 2) failedCopy

/-- Inputs are the raw added term and the decoded removed list. -/
def statRemovalMatches (p : Program 2) : Program 2 :=
  .composition (flatMap (statRemovalBlock p)) ![.projection 1,.projection 0]

def someStatRemoved (p : Program 2) : Program 2 :=
  .composition ltTest ![constantZero 2,statRemovalMatches p]

def allStatRemoved (p : Program 2) : Program 2 :=
  allCopyRelations (someStatRemoved p)

def OpenStatRemovalScan : Prop :=
  ∀ (p : Program 2) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (added removed child : OTerm α) (goal : Formula α),
    D B Γ (programGraph (allStatRemoved p) (suc z) ![added,removed]) →
    D B Γ (memberGraph added child) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (owner : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (memberGraph (removed.relabel j) owner) →
      D B Δ (programGraph p (suc z) ![owner,child.relabel j]) →
      D B Δ (goal.relabel j)) →
    D B Γ goal

def StatRemovalScanNumeric : Prop :=
  ∀ (p : Program 2) (added removed : List Nat),
    evaluate (allStatRemoved p) (numbersNumber added ::ᵥ numbersNumber removed ::ᵥ nil) =
      (added.all (fun a => removed.any (fun r => evaluate p (r ::ᵥ a ::ᵥ nil) == 1))).toNat

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatRemovedScanTargetsV1
