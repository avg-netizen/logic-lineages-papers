module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmissionOpenTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedValidityTargets

/-! Actual successful terms and argument lists expose original packed shapes. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmissionShapeTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCoverSelectedValidityTargets (layout headersAt)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3 (termGuard argsGuard)
open Paper16AccessibilityMilestoneStructuralStackAdmissionOpenTargetsV1 (valid)

def GuardHeaders : Prop :=
  ∀ (Ann Ty Head Arrow : Program 1) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (raw : OTerm α),
    Nonempty (Derivation B Γ (valid (termGuard Ann Ty Head Arrow) raw)) →
    Nonempty (Derivation B Γ (headersAt layout raw))

def GuardArgumentCases : Prop :=
  ∀ (Ann Ty Head Arrow : Program 1) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (raw : OTerm α) (goal : Formula α),
    let T := termGuard Ann Ty Head Arrow
    let A := argsGuard Ann Ty Head Arrow
    Nonempty (Derivation B Γ (valid A raw)) →
    (Nonempty (Derivation B (eqn raw z :: Γ) goal)) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (head tail : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      Nonempty (Derivation B Δ (eqn (raw.relabel j) (rawCons head tail))) →
      Nonempty (Derivation B Δ (valid T head ⊓ valid A tail)) →
      Nonempty (Derivation B Δ (goal.relabel j))) →
    Nonempty (Derivation B Γ goal)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmissionShapeTargetsV1
