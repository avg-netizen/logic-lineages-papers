module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextInstalledFrameTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextPairOpenTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextChildOwnTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalLiteralFirstTickAllCasesProof (TickAt)
open NumberedWindowInternalLiteralLambdaContextOwnRunProof (fullLambdaFallback)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalSparseFieldCell (cellHead)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z unary rawCons)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot)
open NumberedWindowInternalSparseRawRun (ownRun)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextCompleteTargetsV1 (completeContextFrames)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextDispatchTargetsV1 (ConstructorFrameKind)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFrameTargetsV1 (frameWitness frameFields pairedChildren)
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headOther)

/-- In all three original constructor contexts, the actual earlier
raw run occurs at the selected focused child and original witness. -/
def OpenInstalledConstructorChildOwn : Prop :=
  ∀ (P : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (h : Nat) (q w r n : OTerm α) (goal : Formula α),
    let F := fullLambdaFallback (headOther completeContextFrames)
    h = 4 ∨ h = 5 → D B Γ (unary cellHead (numeral h) q) →
    D B Γ (programGraph F (suc n) ![q,w,r]) →
    D B Γ (TickAt P F z (suc n) q w r) → D B Γ (bit (ownRun P F) ![q,w,r]) →
    (∀ (tag root arity slot : Nat) (kept : List Nat) (β : Type) (j : α → β)
      (Δ : List (Formula β)) (a k b : OTerm β),
      ConstructorFrameKind tag root arity slot kept → (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      D B Δ (bit (frameWitness tag) ![q.relabel j,w.relabel j,r.relabel j]) →
      D B Δ (bit (frameFields root arity kept) ![q.relabel j,w.relabel j,r.relabel j]) →
      D B Δ (programGraph (pairedChildren slot) (rawCons a b) ![q.relabel j,w.relabel j,r.relabel j]) →
      D B Δ (programGraph (frameSlot 1 1) k ![q.relabel j,w.relabel j,r.relabel j]) →
      D B Δ (ltF k (w.relabel j)) → D B Δ (bit (ownRun P F) ![a,k,b]) →
      D B Δ (goal.relabel j)) → D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextChildOwnTargetsV1
