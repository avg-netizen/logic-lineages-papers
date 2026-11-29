module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextCompleteTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextPairOpenTargetsV1
public import LogicLineages.OrdinalComparison.TerminationOrdering.SourceComputabilityFormulaSupportProof

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextDispatchTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalSparseFieldCell (cellHead)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc unary)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextCompleteTargetsV1 (completeContextFrames)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFrameTargetsV1

def ConstructorFrameKind (tag head arity slot : Nat) (kept : List Nat) : Prop :=
  (tag,head,arity,slot,kept) = (2,4,2,1,[0]) ∨
  (tag,head,arity,slot,kept) = (3,5,5,3,[0,1,2,4]) ∨
  (tag,head,arity,slot,kept) = (4,5,5,4,[0,1,2,3])

/-- Every positive contextual frame at a constructor is one of the
three actual argument frames on the same source, witness and target. -/
def OpenConstructorContextDispatch : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (head : Nat)
    (q w r n : OTerm α) (goal : Formula α),
    (head = 4 ∨ head = 5) → D B Γ (unary cellHead (numeral head) q) →
    D B Γ (programGraph completeContextFrames (suc n) ![q,w,r]) →
    (∀ (tag h arity slot : Nat) (kept : List Nat) (Δ : List (Formula α)),
      ConstructorFrameKind tag h arity slot kept → (∀ f ∈ Γ, f ∈ Δ) →
      D B Δ (bit (frameWitness tag) ![q,w,r]) →
      D B Δ (bit (frameFields h arity kept) ![q,w,r]) →
      D B Δ (programGraph (childFrame slot) (suc n) ![q,w,r]) →
      D B Δ goal) → D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextDispatchTargetsV1
