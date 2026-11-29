module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatCoordinatesTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatReportScopeTargetsV1

/-! Compute the two actual changing canonical constructor coordinates from
the two real physical slot lists in one original context. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextMovingTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open ID1Completion.SourceComputabilityCompletion.OriginalNumericListSort (sort)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalDirectBoundaryGuardsTargets (typedScratch)
open NumberedWindowInternalDirectTypedListTargets (parsedPayload)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalFunctionalRawRepackProof (repackGraph)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (baseSlots extraSlots coordinateBag addressSlots)
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (guardedChildLeast)
open Paper16AccessibilityMilestoneSharedExchangeInstHeadTargetsV1 (SelectedConstructorScratchStable)
open Paper16AccessibilityMilestoneWrappedJoinedSelectScratchTargetsV1 (PositiveSlotScalars)

structure ContextMovingReports (i : Program 1) (L : Program 3) (types : List Nat) (extra : Bool)
    (B : Positive (Fin 1)) {α : Type} (Γ : List (Formula α)) (ctx ty : OTerm α)
    (selected raw mapped sorted coordinate : Fin 2 → OTerm α) : Prop where
  physical : ∀ k, D B Γ (programGraph (addressSlots L types) (mapped k) ![raw k,ctx])
  ordered : ∀ k, D B Γ (unary sort (sorted k) (mapped k))
  packed : ∀ k, D B Γ (repackGraph (coordinate k) (sorted k))
  typed : ∀ k, D B Γ (unary (typedScratch i) (suc z) (sorted k))
  canonical : ∀ k, D B Γ (unary (coordinateBag i L types extra) (coordinate k)
    (addressTerm ctx ty (selected k)))

def OpenContextMovingCoordinates : Prop :=
  ∀ (i : Program 1) (Q L : Program 3) (types : List Nat) (extra : Bool),
    let G := guardedChildLeast Q L
    let reader := if extra then extraSlots else baseSlots
    SelectedConstructorScratchStable i Q L types →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
      (ctx ty : OTerm α) (seeds selected slots parsed : Fin 2 → OTerm α) (goal : Formula α),
      PositiveSlotScalars B Γ i G types ctx →
      (∀ k, D B Γ (unary (header 4 2) (suc z) (seeds k)) ∨ D B Γ (unary (header 5 5) (suc z) (seeds k))) →
      (∀ k, D B Γ (programGraph L (suc (selected k)) ![ctx,ty,seeds k])) →
      (∀ k, D B Γ (unary reader (slots k) (addressTerm ctx ty (seeds k)))) →
      (∀ k, D B Γ (unary parsedPayload (parsed k) (slots k))) →
      (∀ (β : Type) (j : α → β) (Δ : List (Formula β))
        (mapped sorted coordinate : Fin 2 → OTerm β),
        (∀ f ∈ Γ, f.relabel j ∈ Δ) →
        ContextMovingReports i G types extra B Δ (ctx.relabel j) (ty.relabel j)
          (fun k => (selected k).relabel j) (fun k => (parsed k).relabel j) mapped sorted coordinate →
        D B Δ (goal.relabel j)) → D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextMovingTargetsV1
