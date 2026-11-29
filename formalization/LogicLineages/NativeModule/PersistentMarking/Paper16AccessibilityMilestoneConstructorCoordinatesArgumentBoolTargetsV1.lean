module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesArgumentTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipTargets

/-! The original membership recursion has exactly the two arithmetic
outputs used by the selected constructor argument program. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesArgumentBoolTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open NumberedWindowInternalSparseScratchMembership (scratchMember)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)

def memberChoice {α : Type} (code key : OTerm α) : Formula α :=
  programGraph scratchMember z ![code,key] ⊔ memberGraph code key

def ScratchMemberBoolean : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (code key : OTerm α),
    Nonempty (Derivation B Γ (memberChoice code key))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesArgumentBoolTargetsV1
