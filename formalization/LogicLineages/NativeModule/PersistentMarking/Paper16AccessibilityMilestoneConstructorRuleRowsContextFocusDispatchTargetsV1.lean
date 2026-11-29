module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextDispatchTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextMemberFramesTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextPairOpenTargetsV1
public import LogicLineages.OrdinalComparison.TerminationOrdering.SourceComputabilityFormulaSupportProof

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusDispatchTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalSparseFieldCell (cellHead)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc unary)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextCompleteTargetsV1 (lambdaAndFunctionFrames)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextDispatchTargetsV1 (ConstructorFrameKind)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextMemberFramesTargetsV1 (framesWith childFrameWith)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFrameTargetsV1

/-- Every positive contextual frame at a constructor is one of the
three actual argument frames on the same source, witness and target. -/
def OpenContextFocusDispatch : Prop :=
  ∀ (focus : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (head : Nat)
    (q w r n : OTerm α) (goal : Formula α),
    (head = 4 ∨ head = 5) → D B Γ (unary cellHead (numeral head) q) →
    D B Γ (programGraph (framesWith focus lambdaAndFunctionFrames) (suc n) ![q,w,r]) →
    (∀ (tag h arity slot : Nat) (kept : List Nat) (Δ : List (Formula α)),
      ConstructorFrameKind tag h arity slot kept → (∀ f ∈ Γ, f ∈ Δ) →
      D B Δ (bit (frameWitness tag) ![q,w,r]) →
      D B Δ (bit (frameFields h arity kept) ![q,w,r]) →
      D B Δ (programGraph (childFrameWith focus slot) (suc n) ![q,w,r]) →
      D B Δ goal) → D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusDispatchTargetsV1
