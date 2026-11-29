module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCursorSuffixTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixPushCursorTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInstalledShiftTargetsV1

/-! Reveal the actual addressed argument at an arbitrary certified cursor. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCursorSelectionTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalEqualityTest (subtract)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (boundTerm)
open NumberedWindowInternalLiteralSingletonShiftHitAtomsMachineProof (shiftHitLiterals)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneCarrierShapeTargetsV2 (HeaderedSyntaxLeaf)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftHit)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackFrameTargetsV1 (frameTerm)
open Paper16AccessibilityMilestoneStructuralStackTypedFrameTargetsV2 (checkedFrame)
open Paper16AccessibilityMilestoneStructuralStackMatrixBoundTargetsV2 (stackAfterLocal)
open Paper16AccessibilityMilestoneStructuralStackCursorSuffixTargetsV1 (cursorSuffix)

def CursorSuffixSelectedCases : Prop :=
  ∀ (scalar : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (dst state : OTerm α) (goal : Formula α),
    Nonempty (Derivation B Γ (cursorSuffix scalar dst state)) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (extra : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      Nonempty (Derivation B Δ (eqn (state.relabel j) (rawCons z extra))) →
      Nonempty (Derivation B Δ (goal.relabel j))) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (store arg tail extra : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      Nonempty (Derivation B Δ (eqn (state.relabel j) (rawCons (rawCons (rawCons store arg) tail) extra))) →
      G B Δ scalar (suc z) ![arg] →
      Nonempty (Derivation B Δ (goal.relabel j))) →
    Nonempty (Derivation B Γ goal)

def CheckedMatrixCursor : Prop :=
  ∀ (scalar : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (src dst bare depth ty index count state : OTerm α),
    G B Γ (checkedFrame scalar) (suc z) ![frameTerm src dst bare] →
    G B Γ subtract count ![depth,index] →
    G B Γ stackAfterLocal state ![bare,depth,boundTerm ty index] →
    Nonempty (Derivation B Γ (cursorSuffix scalar dst state))

def OpenInstalledShiftHitCases : Prop :=
  ∀ (Va : Program 1), HeaderedSyntaxLeaf Va →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (amount raw : OTerm α) (goal : Formula α),
    let H := shiftHitLiterals Va (matrixShiftHit Va)
    G B Γ Va (suc z) ![raw] →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (out : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      G B Δ H (suc out) ![raw.relabel j,amount.relabel j] →
      Nonempty (Derivation B Δ (goal.relabel j))) →
    Nonempty (Derivation B Γ goal)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCursorSelectionTargetsV1
