module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesArgumentBoolTargetsV1
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListCodecSupportProof

/-! An accepted selected member of one actual scratch cell is its
head or is an accepted member of the actual tail. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMemberConsTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)

def ScratchMemberConsCases : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (code h t a : OTerm α),
    Nonempty (Derivation B Γ (consGraph code h t)) →
    Nonempty (Derivation B Γ (memberGraph code a)) →
    Nonempty (Derivation B Γ (eqn h a ⊔ memberGraph t a))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMemberConsTargetsV1
