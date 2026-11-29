module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsOpenTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseTypedRawTargets

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsClosedFrontTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCoverNumberedLayerTargets (numberedTerm)
open NumberedWindowInternalLiteralRootDispatchNumericProof (LeafFit)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z unary)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot)
open NumberedWindowInternalSparseTypedRawTargets (ActualRawSyntax)
open NumberedWindowRootDispatchAlgorithm (fixed)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsLiteralTargetsV1 (fAbsFrontLeaf nonzeroBit)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsOpenTargetsV1 (FAbsLiteralReports)

def fAbsSourceExtras : Program 3 := .composition parser ![frameSlot 4 0]

def fAbsBodyTyped (V : Program 1) : Program 3 := .composition V ![frameSlot 1 2]

def fAbsClosedFrontLeaf (V : Program 1) (leaves : Nat → Program 3) (tag : Nat) : Program 3 :=
  if tag = 5 then conjunction (fAbsFrontLeaf leaves tag)
    (conjunction (nonzeroBit fAbsSourceExtras) (fAbsBodyTyped V))
  else fAbsFrontLeaf leaves tag

def FAbsClosedFrontFit : Prop :=
  ∀ V, ActualRawSyntax V → ∀ entries heads leaves, LeafFit (fixed entries heads) leaves →
    LeafFit (fixed entries heads) (fAbsClosedFrontLeaf V leaves)

/-- The original accepted FAbs leaf now contains the physical parse
of its input extras and the syntax report for the actual emitted body. -/
def FAbsClosedFrontOpen : Prop :=
  ∀ (V : Program 1) (leaves : Nat → Program 3) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (q w r : OTerm α) (goal : Formula α),
    D B Γ (bit (fAbsClosedFrontLeaf V leaves 5) ![q,w,r]) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (f d c l bs es old : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      D B Δ (bit (leaves 5) ![q.relabel j,w.relabel j,r.relabel j]) →
      FAbsLiteralReports B Δ (q.relabel j) (w.relabel j) (r.relabel j) f d c l bs es →
      D B Δ (programGraph fAbsSourceExtras (suc old) ![q.relabel j,w.relabel j,r.relabel j]) →
      D B Δ (unary V (suc z) (numberedTerm f c l bs es)) → D B Δ (goal.relabel j)) → D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsClosedFrontTargetsV1
