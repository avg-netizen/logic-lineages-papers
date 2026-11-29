module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatMappedBagsTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatSortTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalFunctionalRawRepackProof

/-! Open the actual Stat parent and partition coordinate programs together
in the same scope before the insertion and original bound scans. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatStreamsTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.SourceComputabilityCompletion.OriginalNumericListSort (sort)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFunctionalRawRepack (repack)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneWrappedJoinedStatMappedBagsTargetsV1 (StatSlotMap)

structure StatStreams (L : Program 3) (types : List Nat) (B : Positive (Fin 1)) {α : Type}
    (Γ : List (Formula α)) (ctx src dst ks rs ads left right : OTerm α)
    (mapped : Fin 7 → OTerm α) (sorted : Fin 2 → OTerm α) (packed : Fin 4 → OTerm α) : Prop where
  slots : StatSlotMap L types B Γ ctx src dst ks rs ads left right
    (mapped 0) (mapped 1) (mapped 2) (mapped 3) (mapped 4) (mapped 5) (mapped 6)
  sourceSort : D B Γ (unary sort (sorted 0) (mapped 0))
  targetSort : D B Γ (unary sort (sorted 1) (mapped 1))
  sourceRepack : D B Γ (unary repack (packed 0) (sorted 0))
  targetRepack : D B Γ (unary repack (packed 1) (sorted 1))
  keptRepack : D B Γ (unary repack (packed 2) (mapped 2))
  removedRepack : D B Γ (unary repack (packed 3) (mapped 3))

def OpenStatStreams : Prop :=
  ∀ (L : Program 3) (types : List Nat) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx src dst ks rs ads left right : OTerm α) (goal : Formula α),
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β))
      (mapped : Fin 7 → OTerm β) (sorted : Fin 2 → OTerm β) (packed : Fin 4 → OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      StatStreams L types B Δ (ctx.relabel j) (src.relabel j) (dst.relabel j)
        (ks.relabel j) (rs.relabel j) (ads.relabel j) (left.relabel j) (right.relabel j) mapped sorted packed →
      D B Δ (goal.relabel j)) →
    D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatStreamsTargetsV1
