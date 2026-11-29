module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureTargetsV3
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsDefinitions
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalStrongInductionDefinitions

/-! Invariance of the actual dense weight fold under the actual current
literal count comparator, on arbitrary original arithmetic inputs. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseWeightedPermutationTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalClosedPrograms (allBlock)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalStrongInduction (below)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureTargetsV3

def weightedPermFields {α : Type} (weight : Program 1) (left : OTerm α) (v : Fin 3 → OTerm α) : Formula α :=
  programGraph permutation (suc z) ![left,v 0] ⊓
    (unary (denseArgumentFold weight) (v 1) left ⊓ unary (denseArgumentFold weight) (v 2) (v 0))

def weightedPermLaw {α : Type} (weight : Program 1) (left : OTerm α) (v : Fin 3 → OTerm α) : Formula α :=
  (weightedPermFields weight left v).imp (eqn (v 1) (v 2))

def weightedPermBody {α : Type} (weight : Program 1) (left : OTerm α) : Formula (α ⊕ Fin 3) :=
  weightedPermLaw weight (left.relabel Sum.inl) (fun i => .var (.inr i))

def weightedPermAt {α : Type} (weight : Program 1) (left : OTerm α) : Formula α :=
  allBlock (weightedPermBody weight left)

def weightedPermMotive {α : Type} (weight : Program 1) : Formula (α ⊕ Fin 1) :=
  weightedPermAt weight (.var (.inr 0))

def weightedPermBelow {α : Type} (weight : Program 1) (left : OTerm α) : Formula α :=
  below (weightedPermMotive weight) left

def DenseWeightedPermutationStep : Prop :=
  ∀ (weight : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (left right l r : OTerm α),
    D B Γ (weightedPermBelow weight left) →
    D B Γ (programGraph permutation (suc z) ![left,right]) →
    D B Γ (unary (denseArgumentFold weight) l left) →
    D B Γ (unary (denseArgumentFold weight) r right) →
    D B Γ (eqn l r)

def OpenDenseWeightedPermutation : Prop :=
  ∀ (weight : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (left right l r : OTerm α),
    D B Γ (programGraph permutation (suc z) ![left,right]) →
    D B Γ (unary (denseArgumentFold weight) l left) →
    D B Γ (unary (denseArgumentFold weight) r right) →
    D B Γ (eqn l r)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseWeightedPermutationTargetsV1
