module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedLowerReadoutTargetsV1

/-! The original positive Mark leaf exposes its actual ordinary and numbered
endpoints and the head, base and empty extra reports used by the wrapper. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedMarkReadTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (markInput labelOutput)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkTargetsV1 (MarkReport labelFrontLeaf)

structure MarkEndpointReports (B : Positive (Fin 1)) {α : Type} (Γ : List (Formula α))
    (q r f bs g t l bs' es' : OTerm α) : Prop where
  source : D B Γ (eqn q (markInput f bs))
  target : D B Γ (eqn r (labelOutput g t l bs' es'))
  sourceHeader : D B Γ (unary (header 4 2) (suc z) q)
  targetHeader : D B Γ (unary (header 5 5) (suc z) r)
  head : D B Γ (eqn f g)
  base : D B Γ (eqn bs bs')
  extras : D B Γ (eqn es' z)

def OpenMarkFrontLeafReport : Prop :=
  ∀ (leaves : Nat → Program 3) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (q payload r : OTerm α),
    D B Γ (bit (labelFrontLeaf leaves 0) ![q,payload,r]) → MarkReport B Γ ![q,payload,r]

def OpenMarkEndpointReports : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (q payload r : OTerm α) (goal : Formula α),
    MarkReport B Γ ![q,payload,r] →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (f bs g t l bs' es' : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      MarkEndpointReports B Δ (q.relabel j) (r.relabel j) f bs g t l bs' es' →
      D B Δ (goal.relabel j)) → D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedMarkReadTargetsV1
