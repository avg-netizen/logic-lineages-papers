module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextFocusZeroReadTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParser
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListCodecSupportProof

/-! Read the original paired raw focus simultaneously with both original
positive parser outputs. The shared prefix and suffix are preserved as
actual dense list reports. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextFocusScratchTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusTargetsV1 (contextFocus)

def OpenContextFocusScratchZero : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (left right a b leftScratch rightScratch : OTerm α) (goal : Formula α),
    D B Γ (programGraph contextFocus (rawCons a b) ![z,left,right]) →
    D B Γ (unary parser (suc leftScratch) left) →
    D B Γ (unary parser (suc rightScratch) right) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (rest : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (consGraph (leftScratch.relabel j) (a.relabel j) rest) →
      D B Δ (consGraph (rightScratch.relabel j) (b.relabel j) rest) →
      D B Δ (goal.relabel j)) → D B Γ goal

def OpenContextFocusScratchSucc : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (position left right a b leftScratch rightScratch : OTerm α) (goal : Formula α),
    D B Γ (programGraph contextFocus (rawCons a b) ![suc position,left,right]) →
    D B Γ (unary parser (suc leftScratch) left) →
    D B Γ (unary parser (suc rightScratch) right) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β))
      (head leftTail rightTail leftTailScratch rightTailScratch : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (programGraph contextFocus (rawCons (a.relabel j) (b.relabel j))
        ![position.relabel j,leftTail,rightTail]) →
      D B Δ (unary parser (suc leftTailScratch) leftTail) →
      D B Δ (unary parser (suc rightTailScratch) rightTail) →
      D B Δ (consGraph (leftScratch.relabel j) head leftTailScratch) →
      D B Δ (consGraph (rightScratch.relabel j) head rightTailScratch) →
      D B Δ (goal.relabel j)) → D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextFocusScratchTargetsV1
