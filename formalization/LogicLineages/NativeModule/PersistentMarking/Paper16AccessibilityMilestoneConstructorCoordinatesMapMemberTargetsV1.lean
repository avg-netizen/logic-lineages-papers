module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMemberConsTargetsV1

/-! The selected mapped head or the actual recursively mapped tail. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMapMemberTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (childAddress prependSlot)

def PrependMappedMemberCases : Prop :=
  ∀ (L : Program 3) (types : List Nat) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (ctx rawHead tailScratch out a : OTerm α),
    Nonempty (Derivation B Γ (programGraph (prependSlot L types) out ![rawHead,tailScratch,ctx])) →
    Nonempty (Derivation B Γ (memberGraph out a)) →
    Nonempty (Derivation B Γ
      (programGraph (childAddress L types) a ![ctx,rawHead] ⊔ memberGraph tailScratch a))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMapMemberTargetsV1
