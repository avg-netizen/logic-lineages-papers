module

public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralCountAllQueriesTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralRootDispatchOpenProof
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.SourceComputabilityCompletion.SixSol20261113.Erasure.SortWeightedTargets

/-! The unchanged constructor coordinate sort preserves the literal count
observer on a physical scratch tape, including multiplicity. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatSortTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open ID1Completion.SourceComputabilityCompletion.OriginalNumericListSort (sort)
open ID1Completion.SourceComputabilityCompletion.SixSol20261113.Erasure.SortWeightedDefinitions (weighted)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralCount (entryCount permutation)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)

def statEntryWeight : Program 2 := ID1Completion.InternalEqualityTest.equalityTest

def OpenStatEntryWeight : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (raw key count : OTerm α),
    D B Γ (programGraph entryCount count ![raw,key]) →
    D B Γ (programGraph (weighted statEntryWeight) count ![raw,key])

def OpenStatSortedPermutation : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (raw sorted : OTerm α),
    D B Γ (unary sort sorted raw) →
    D B Γ (programGraph permutation (suc z) ![sorted,raw])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatSortTargetsV1
