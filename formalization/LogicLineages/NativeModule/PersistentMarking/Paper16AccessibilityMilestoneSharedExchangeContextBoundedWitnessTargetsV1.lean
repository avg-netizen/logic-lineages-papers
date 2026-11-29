module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextSingletonFuelTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneTargetsV2
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePassWindowTargets

/-! The bounded replacement required by the original contextual singleton
path at a fixed installed window and its actual source body. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextBoundedWitnessTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open ID1Completion.SourcePresentation (sourceBody)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatFuelTargetsV1 (wrappedWitnessProgram)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)

def BoundedContextWitnessAt {S : Spine.Signature} {K : List Ty} {W : List ProbeTy}
    (A : InstalledWindow S K W) (c : Nat) (Q : Program 3) : Prop :=
  let B := sourceBody A.presentation c
  ∀ (α : Type) (Γ : List (Formula α)) (ctx ty q incoming r cap bound : OTerm α) (goal : Formula α),
    D B Γ (windowAt Q ctx ty q) → D B Γ (windowAt Q ctx ty r) →
    D B Γ (programGraph A.raw (suc z) ![ctx,ty,q,incoming,r]) →
    D B Γ (ltF q cap) → D B Γ (ltF r cap) →
    D B Γ (unary wrappedWitnessProgram bound cap) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (fresh : OTerm β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) →
      D B Δ (programGraph A.raw (suc z) ![ctx.relabel j,ty.relabel j,q.relabel j,fresh,r.relabel j]) →
      D B Δ (ltF fresh (suc (bound.relabel j))) → D B Δ (goal.relabel j)) →
    D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextBoundedWitnessTargetsV1
