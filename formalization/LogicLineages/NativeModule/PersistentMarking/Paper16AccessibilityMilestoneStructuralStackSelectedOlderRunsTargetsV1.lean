module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixFusionZeroHitTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCursorSelectionTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackScalarFrameTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAuxiliaryWindowsTargetsV1

/-! All older physical matrix runs are chosen from one admitted frame. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackSelectedOlderRunsTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalFreshProbeParsedEmitter (rawLeast)
open NumberedWindowInternalLiteralFiniteScalarGuardProof (finiteScalar)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open NumberedWindowInternalLiteralNormalizedAuxSyntaxProof (unitAuxSyntax)
open NumberedWindowInternalLiteralSingletonShiftHitAtomsMachineProof (shiftHitLiterals)
open NumberedWindowInternalSparseCanonicalAddressThinDefinitions (addressScalar)
open Paper16AccessibilityMilestoneCarrierShapeTargetsV2 (HeaderedSyntaxLeaf)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftHit)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftTargetsV1 (zeroShiftSyntax)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackFrameTargetsV1 (frameTerm)
open Paper16AccessibilityMilestoneStructuralStackTypedFrameTargetsV2 (checkedFrame)
open Paper16AccessibilityMilestoneStructuralStackMatrixFusionNewestTargetsV1 (BoundFusionRuns)

def LiveFrameAddress : Prop :=
  ∀ (s : Settings) (base : Program 2) (T V TV M cv : Program 1) (L : Program 3) (codes : List Nat)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (address : OTerm α) (goal : Formula α),
    let Q := joinedAuxiliaryWindow s base T V TV M
    let scalar := finiteScalar (addressScalar cv TV Q L) codes
    let Va := unitAuxSyntax V TV
    G B Γ scalar (suc z) ![address] →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (raw : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      G B Δ rawLeast raw ![address.relabel j] →
      G B Δ Va (suc z) ![raw] →
      Nonempty (Derivation B Δ (goal.relabel j))) →
    Nonempty (Derivation B Γ goal)

def SelectedOlderBoundRuns : Prop :=
  ∀ (s : Settings) (base : Program 2) (T V₀ TV M cv : Program 1) (L : Program 3) (codes : List Nat),
    let V := zeroShiftSyntax V₀ TV
    let Va := unitAuxSyntax V TV
    let H := shiftHitLiterals Va (matrixShiftHit Va)
    let scalar := finiteScalar (addressScalar cv TV (joinedAuxiliaryWindow s base T V TV M) L) codes
    HeaderedSyntaxLeaf Va →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
      (src dst old entry arg depth ty index gap : OTerm α) (goal : Formula α),
    G B Γ (checkedFrame scalar) (suc z) ![frameTerm src dst old] →
    Nonempty (Derivation B Γ (eqn index (OrdinaryArithmetic.addTerm (suc depth) gap))) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (before after : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      BoundFusionRuns H B Δ (old.relabel j) (entry.relabel j) (arg.relabel j)
        (depth.relabel j) (ty.relabel j) (index.relabel j) before after →
      Nonempty (Derivation B Δ (goal.relabel j))) →
    Nonempty (Derivation B Γ goal)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackSelectedOlderRunsTargetsV1
