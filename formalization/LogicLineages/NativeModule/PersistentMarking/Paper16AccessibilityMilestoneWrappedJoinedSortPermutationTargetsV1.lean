module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSortEraseTargetsV2
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralCountDefinitions

/-! Two accepted scratch permutations sort to an identical value of the
original constructor sort. The inputs and both reports remain open. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSortPermutationTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalApplicationCertificateConstructors (graph1 graph2)
open ID1Completion.InternalClosedPrograms (allBlock)
open ID1Completion.InternalStrongInduction (below)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open ID1Completion.SourceComputabilityCompletion.OriginalNumericListSort (sort)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)

def sortedPermutationReports {α : Type} (left right x y : OTerm α) : Formula α :=
  graph2 permutation (suc z) left right ⊓ (graph1 sort x left ⊓ graph1 sort y right)

def sortedPermutationClause {α : Type} (left right x y : OTerm α) : Formula α :=
  (sortedPermutationReports left right x y).imp (eqn x y)

def sortedPermutationMatrix {α : Type} (left : OTerm α) : Formula (α ⊕ Fin 3) :=
  let v : Fin 3 → OTerm (α ⊕ Fin 3) := fun i => .var (.inr i)
  sortedPermutationClause (left.relabel Sum.inl) (v 0) (v 1) (v 2)

def sortedPermutationAt {α : Type} (left : OTerm α) : Formula α :=
  allBlock (sortedPermutationMatrix left)

def sortedPermutationPredicate {α : Type} : Formula (α ⊕ Fin 1) :=
  sortedPermutationAt (.var (.inr 0))

def sortedPermutationBelow {α : Type} (left : OTerm α) : Formula α :=
  below sortedPermutationPredicate left

def SortRespectsScratchPermutation : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (left right x y : OTerm α),
    D B Γ (sortedPermutationReports left right x y) → D B Γ (eqn x y)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSortPermutationTargetsV1
