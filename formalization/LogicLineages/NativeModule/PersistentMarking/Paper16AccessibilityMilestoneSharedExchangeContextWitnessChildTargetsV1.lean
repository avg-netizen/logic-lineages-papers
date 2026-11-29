module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextWitnessInductionTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextFrameFuelTargetsV1

/-! The actual smaller admitted child at its original typing and
paired endpoint budget supplies a positive replacement and its lower fuel. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextWitnessChildTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelTargetsV1 (wrappedFuelLoop)
open Paper16AccessibilityMilestoneSharedExchangeContextPackedFuelTargetsV1 (successorCount)
open Paper16AccessibilityMilestoneSharedExchangeContextWitnessInductionTargetsV1 (boundedContextBelow boundedContextResult)

def OpenContextWitnessChild : Prop :=
  ∀ (steps : Nat) (Q : Program 3) (raw : Program 5) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (ctx ty a child b parent coordinate count cap : OTerm α) (goal : Formula α),
    D B Γ (boundedContextBelow Q raw parent) → D B Γ (ltF child parent) →
    D B Γ (windowAt Q ctx ty a) → D B Γ (windowAt Q ctx ty b) →
    D B Γ (programGraph raw (suc z) ![ctx,ty,a,child,b]) →
    D B Γ (ltF (successorCount steps a) (suc count)) →
    D B Γ (ltF (successorCount steps b) (suc count)) →
    D B Γ (ltF (successorCount steps coordinate) (suc count)) →
    D B Γ (ltF count (suc cap)) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (n bound fresh : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      D B Δ (boundedContextResult raw (ctx.relabel j) (ty.relabel j) (a.relabel j) (b.relabel j) bound fresh) →
      D B Δ (ltF (coordinate.relabel j) (suc n)) →
      D B Δ (ltF (successorCount steps n) (suc (count.relabel j))) →
      D B Δ (programGraph wrappedFuelLoop bound ![n,cap.relabel j]) →
      D B Δ (goal.relabel j)) →
    D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextWitnessChildTargetsV1
