module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesSlotOriginTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesSortOriginTargetsV1

/-! Recover the original raw seed under the physical selected scratch,
sort and list-map executions. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesScratchOriginTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalDirectTypedListTargets (parsedPayload)
open NumberedWindowInternalFreshProbeParsedEmitter (rawContext)
open NumberedWindowInternalSparsePathEnvelope (applyUnary)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1

def ConstructorScratchSlotOrigin : Prop :=
  ∀ (i : Program 1) (L : Program 3) (types : List Nat) (extras : Bool)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (x scratch a : OTerm α) (goal : Formula α),
    Nonempty (Derivation B Γ (unary (scratchBag i L types extras) scratch x)) →
    Nonempty (Derivation B Γ (memberGraph scratch a)) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (ctx seeds seed : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      Nonempty (Derivation B Δ (unary rawContext ctx (x.relabel j))) →
      Nonempty (Derivation B Δ
        (unary (applyUnary parsedPayload (if extras then extraSlots else baseSlots)) seeds (x.relabel j))) →
      Nonempty (Derivation B Δ (memberGraph seeds seed)) →
      Nonempty (Derivation B Δ (programGraph (childAddress L types) (a.relabel j) ![ctx,seed])) →
      Nonempty (Derivation B Δ (goal.relabel j))) →
    Nonempty (Derivation B Γ goal)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesScratchOriginTargetsV1
