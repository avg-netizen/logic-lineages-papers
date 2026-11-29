module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackPrefixContextTargetsV1

/-! Read the two matching physical binder cells in a positive prefixed context. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackPrefixCasesTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparseFieldCell (cellGood)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackLexicalMatrixContextTargetsV1 (prefixStep prefixMatchTest)
open Paper16AccessibilityMilestoneStructuralStackPrefixContextTargetsV1 (prefixContext)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixTargetsV1 (matrixContextAt)

def PositivePrefixRelation (R : Program 2) : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (input state : OTerm α),
    G B Γ R (suc z) ![input,state] → G B Γ cellGood (suc z) ![state]

def PrefixMatchCases : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (src dst : OTerm α)
    (goal : Formula α),
    G B Γ prefixMatchTest (suc z) ![rawCons src dst] →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (dom s t : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      Nonempty (Derivation B Δ (eqn (src.relabel j) (rawCons dom s))) →
      Nonempty (Derivation B Δ (eqn (dst.relabel j) (rawCons dom t))) →
      Nonempty (Derivation B Δ (goal.relabel j))) →
    Nonempty (Derivation B Γ goal)

def PrefixContextZero : Prop :=
  ∀ (R : Program 2) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (input src dst : OTerm α),
    Nonempty (Derivation B Γ (matrixContextAt (prefixContext R) input z src dst)) →
    G B Γ R (suc z) ![input,rawCons src dst]

def PrefixContextSucc : Prop :=
  ∀ (R : Program 2), PositivePrefixRelation R →
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (input depth src dst : OTerm α) (goal : Formula α),
    Nonempty (Derivation B Γ (matrixContextAt (prefixContext R) input (suc depth) src dst)) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (dom s t : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      Nonempty (Derivation B Δ (eqn (src.relabel j) (rawCons dom s))) →
      Nonempty (Derivation B Δ (eqn (dst.relabel j) (rawCons dom t))) →
      Nonempty (Derivation B Δ (matrixContextAt (prefixContext R)
        (input.relabel j) (depth.relabel j) s t)) →
      Nonempty (Derivation B Δ (goal.relabel j))) →
    Nonempty (Derivation B Γ goal)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackPrefixCasesTargetsV1
