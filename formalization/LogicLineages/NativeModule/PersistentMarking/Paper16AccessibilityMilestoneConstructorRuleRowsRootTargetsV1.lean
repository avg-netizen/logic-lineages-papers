module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneHeadRawStepTargetsV2
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralFirstTickAllCasesProof

/-! The actual constructor root dispatch in the head window. Six
constructor rule leaf calls are exposed at the original payload, and a
seventh root case emits the checked bottom shape. The beta leaf cannot
accept an ordinary or numbered constructor source. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsRootTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z unary)
open NumberedWindowInternalSparsePathEnvelope (nodeGood)
open NumberedWindowInternalSparseFieldCell (cellHead)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot)
open NumberedWindowInternalSparseRawTick (rootCall rootTest)
open NumberedWindowInternalSparseRawRun (ownRun)
open NumberedWindowInternalLiteralFirstTickAllCasesProof (TickAt)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalLiteralRootDispatchNumericProof (root shapes guard)
open NumberedWindowInternalLiteralAuxRootLeaf (leafAtAuxiliary)
open NumberedWindowInternalLiteralAtomicTickNumericProof (atomicRoot)
open NumberedWindowInternalLiteralBetaLeafProof (withBetaLeaf)
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headFrontLeaf)

def ConstructorRootCases : Prop :=
  ∀ (Vb : Program 1) (U : Program 2) (leaves : Nat → Program 3) (head : Nat),
    head = 4 ∨ head = 5 →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (q w r : OTerm α) (goal : Formula α),
    let P := atomicRoot (root (leafAtAuxiliary (withBetaLeaf Vb U (headFrontLeaf leaves))))
    D B Γ (unary cellHead (numeral head) q) →
    D B Γ (bit (rootCall P) ![q,w,r]) →
    (∀ (tag arity : Nat), (tag,arity) ∈ shapes → tag < 6 →
      ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (payload : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (programGraph (frameSlot 0 1) payload ![q.relabel j,w.relabel j,r.relabel j]) →
      D B Δ (bit (guard tag arity) ![q.relabel j,payload,r.relabel j]) →
      D B Δ (bit (headFrontLeaf leaves tag) ![q.relabel j,payload,r.relabel j]) →
      D B Δ (goal.relabel j)) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (unary (nodeGood (literal 1 3) 1) (suc z) (r.relabel j)) →
      D B Δ (goal.relabel j)) →
    D B Γ goal

/-- The first successful tick at the original constructor tape is a
literal root or a nonzero contextual callback. This reports the exact
physical callback, to be decoded by the argument context cases. -/
def ConstructorOwnCases : Prop :=
  ∀ (P F : Program 3) (head : Nat), head = 4 ∨ head = 5 →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (q w r : OTerm α) (goal : Formula α),
    D B Γ (unary cellHead (numeral head) q) →
    D B Γ (bit (ownRun P F) ![q,w,r]) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (bit rootTest ![q.relabel j,w.relabel j,r.relabel j]) →
      D B Δ (bit (rootCall P) ![q.relabel j,w.relabel j,r.relabel j]) →
      D B Δ (goal.relabel j)) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (n : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (programGraph F (suc n) ![q.relabel j,w.relabel j,r.relabel j]) →
      D B Δ (TickAt P F z (suc n) (q.relabel j) (w.relabel j) (r.relabel j)) →
      D B Δ (bit (ownRun P F) ![q.relabel j,w.relabel j,r.relabel j]) →
      D B Δ (goal.relabel j)) →
    D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsRootTargetsV1
