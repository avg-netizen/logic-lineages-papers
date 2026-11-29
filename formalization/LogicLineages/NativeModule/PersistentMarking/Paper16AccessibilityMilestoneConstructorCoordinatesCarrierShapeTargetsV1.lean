module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesArgumentDepthTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierShapeTargetsV2

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesCarrierShapeTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.SourcePresentation
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalFreshProbeParsedEmitter (rawLeast)
open NumberedWindowInternalNeutralFactsTargets (D atom)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneCarrierShapeTargetsV2 (CarrierShapeCases)
open Paper16AccessibilityMilestoneConstructorCoordinatesArgumentDepthTargetsV1 (ConstructorPackedShape)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (constructorHead)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (carrierOn)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)

def ConstructorCarrierShape : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (Q : Program 3) (c : Nat), CarrierShapeCases A c Q →
    ∀ (α : Type) (Γ : List (Formula α)) (x : OTerm α) (goal : Formula α),
      D A.presentation c Γ (carrierOn A c x) →
      D A.presentation c Γ (atom constructorHead x) →
      (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (raw : OTerm β),
        (∀ p ∈ Γ, p.relabel j ∈ Δ) →
        D A.presentation c Δ (unary rawLeast raw (x.relabel j)) →
        ConstructorPackedShape (B := sourceBody A.presentation c) Δ raw →
        D A.presentation c Δ (goal.relabel j)) →
      D A.presentation c Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesCarrierShapeTargetsV1
