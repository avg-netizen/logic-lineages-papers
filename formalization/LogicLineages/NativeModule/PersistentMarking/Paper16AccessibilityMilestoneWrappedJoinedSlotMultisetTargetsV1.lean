module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedAddressSlotsTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedScratchSwapTargetsV1

/-! The actual optional address prepend respects the original count
permutation, including the branch for a missing child address. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSlotMultisetTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (prependSlot)

def PrependSlotPreservesPermutation : Prop :=
  ∀ (L : Program 3) (types : List Nat) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (seed ctx left right x y : OTerm α),
    D B Γ (programGraph permutation (suc z) ![left,right]) →
    D B Γ (programGraph (prependSlot L types) x ![seed,left,ctx]) →
    D B Γ (programGraph (prependSlot L types) y ![seed,right,ctx]) →
    D B Γ (programGraph permutation (suc z) ![x,y])

def TwoPrependSlotsCommuteUpToPermutation : Prop :=
  ∀ (L : Program 3) (types : List Nat) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (a b ctx tail ta tb x y : OTerm α),
    D B Γ (programGraph (prependSlot L types) ta ![a,tail,ctx]) →
    D B Γ (programGraph (prependSlot L types) tb ![b,tail,ctx]) →
    D B Γ (programGraph (prependSlot L types) x ![a,tb,ctx]) →
    D B Γ (programGraph (prependSlot L types) y ![b,ta,ctx]) →
    D B Γ (programGraph permutation (suc z) ![x,y])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSlotMultisetTargetsV1
