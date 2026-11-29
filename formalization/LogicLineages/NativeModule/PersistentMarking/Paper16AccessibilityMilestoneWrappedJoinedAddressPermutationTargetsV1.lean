module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedAddressEraseTargetsV1

/-! A positive original scratch permutation is preserved by the actual
optional constructor address map in a single original parent context. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedAddressPermutationTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open ID1Completion.InternalApplicationCertificateConstructors (graph2)
open ID1Completion.InternalClosedPrograms (allBlock)
open ID1Completion.InternalStrongInduction (below)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (addressSlots)

def addressPermutationReports {α : Type} (L : Program 3) (types : List Nat)
    (left right ctx x y : OTerm α) : Formula α :=
  graph2 permutation (suc z) left right ⊓
    (graph2 (addressSlots L types) x left ctx ⊓ graph2 (addressSlots L types) y right ctx)

def addressPermutationClause {α : Type} (L : Program 3) (types : List Nat)
    (left right ctx x y : OTerm α) : Formula α :=
  (addressPermutationReports L types left right ctx x y).imp (graph2 permutation (suc z) x y)

def addressPermutationMatrix {α : Type} (L : Program 3) (types : List Nat) (left : OTerm α) :
    Formula (α ⊕ Fin 4) :=
  let v : Fin 4 → OTerm (α ⊕ Fin 4) := fun i => .var (.inr i)
  addressPermutationClause L types (left.relabel Sum.inl) (v 0) (v 1) (v 2) (v 3)

def addressPermutationAt {α : Type} (L : Program 3) (types : List Nat) (left : OTerm α) :
    Formula α :=
  allBlock (addressPermutationMatrix L types left)

def addressPermutationPredicate {α : Type} (L : Program 3) (types : List Nat) :
    Formula (α ⊕ Fin 1) :=
  addressPermutationAt L types (.var (.inr 0))

def addressPermutationBelow {α : Type} (L : Program 3) (types : List Nat) (left : OTerm α) :
    Formula α :=
  below (addressPermutationPredicate L types) left

def AddressSlotsRespectsPermutation : Prop :=
  ∀ (L : Program 3) (types : List Nat) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (left right ctx x y : OTerm α),
    D B Γ (addressPermutationReports L types left right ctx x y) →
    D B Γ (programGraph permutation (suc z) ![x,y])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedAddressPermutationTargetsV1
