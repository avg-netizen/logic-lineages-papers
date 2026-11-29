module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAuxiliaryWindowsTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixApplicationTargetsV2
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralStrictMeasuredMemoTransportProof

/-! A genuine strong-induction step for the auxiliary raw case. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAuxiliaryTypingTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open NumberedWindowInternalLiteralStrictMeasuredMemoTransportProof (selectedBiAuxType)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1 (singletonMatrixValue)

def AuxiliaryMatrixTypingStep : Prop :=
  ∀ (s : Settings) (base : Program 2) (T V TV baseM : Program 1) (bound : Program 3)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (input depth src dst dom cod fn arg image : OTerm α),
    let raw := auxiliaryTerm dom cod fn arg
    let Q := joinedAuxiliaryWindow s base (selectedBiAuxType s T TV) V TV baseM
    Nonempty (Derivation B Γ (windowAt Q src cod raw)) →
    G B Γ (singletonMatrixValue bound) (suc image) ![input,depth,raw] →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (child ty out : OTerm β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) →
      Nonempty (Derivation B Δ (ltF child (auxiliaryTerm (dom.relabel j) (cod.relabel j)
        (fn.relabel j) (arg.relabel j)))) →
      Nonempty (Derivation B Δ (windowAt Q (src.relabel j) ty child)) →
      G B Δ (singletonMatrixValue bound) (suc out) ![input.relabel j,depth.relabel j,child] →
      Nonempty (Derivation B Δ (windowAt Q (dst.relabel j) ty out))) →
    Nonempty (Derivation B Γ (windowAt Q dst cod image))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAuxiliaryTypingTargetsV1
