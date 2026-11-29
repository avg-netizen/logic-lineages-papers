module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneTargetsV2
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralOriginAndConsProof

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextOriginTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAccessibilityRules (certificate edge)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalNeutralFactsTargets (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (coordinateBag scratchBag constructorArgument)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)

/-- An actual member of the target coordinate is either a source
argument or a positive reduct of an actual source argument. The
same selected slot mapper supplies both raw and scratch coordinates. -/
def ContextArgumentOrigin : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (c : Nat) (slot : Program 3) (extra : Bool)
    (α : Type) (Γ : List (Formula α)) (x y src dst w s t key : OTerm α) (goal : Formula α),
    let types := K.map NumberedWindowArithmeticTyCode.encodeTy
    let raw := coordinateBag A.scalar slot types extra
    let scratch := scratchBag A.scalar slot types extra
    let arg := constructorArgument A.scalar slot types
    D A.presentation c Γ (unary raw src x) →
    D A.presentation c Γ (unary raw dst y) →
    D A.presentation c Γ (unary scratch s x) →
    D A.presentation c Γ (unary scratch t y) →
    D A.presentation c Γ (certificate A.presentation true c src dst w) →
    D A.presentation c Γ (memberGraph t key) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D A.presentation c Δ (programGraph arg (suc z) ![x.relabel j,key.relabel j]) →
      D A.presentation c Δ (goal.relabel j)) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (dom : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D A.presentation c Δ (programGraph arg (suc z) ![x.relabel j,dom]) →
      D A.presentation c Δ (edge A.presentation false c dom (key.relabel j)) →
      D A.presentation c Δ (goal.relabel j)) →
    D A.presentation c Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextOriginTargetsV1
