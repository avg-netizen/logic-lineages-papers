module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedLowerAssembleTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedLowerReadoutTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeInstHeadTargetsV1

/-! Lower starts with equal physical argument slots. Both original scratch
reports can then be transferred independently to their selected leasts. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedLowerBagsTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (guardedChildLeast)
open Paper16AccessibilityMilestoneSharedExchangeInstHeadTargetsV1 (SelectedConstructorScratchStable)
open Paper16AccessibilityMilestoneWrappedJoinedLowerAssembleTargetsV1 (SharedLowerBags)
open Paper16AccessibilityMilestoneWrappedJoinedLowerReadoutTargetsV1 (LowerEndpointReports)

def OpenLowerCanonicalBagsFromScratchStable : Prop :=
  ∀ (i : Program 1) (Q L : Program 3) (types : List Nat),
    SelectedConstructorScratchStable i Q L types →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
      (ctx ty q r src dst f t l bs es g t' l' bs' es' : OTerm α) (goal : Formula α),
      D B Γ (programGraph L (suc src) ![ctx,ty,q]) →
      D B Γ (programGraph L (suc dst) ![ctx,ty,r]) →
      LowerEndpointReports B Γ q r f t l bs es g t' l' bs' es' →
      (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (base extra coord : OTerm β),
        (∀ h ∈ Γ, h.relabel j ∈ Δ) →
        SharedLowerBags i (guardedChildLeast Q L) types B Δ
          (addressTerm (ctx.relabel j) (ty.relabel j) (src.relabel j))
          (addressTerm (ctx.relabel j) (ty.relabel j) (dst.relabel j)) base extra coord →
        D B Δ (goal.relabel j)) → D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedLowerBagsTargetsV1
