module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixFrameTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixApplicationTargetsV2

/-! Recover both genuine recursive images and the parent's selected
destination from one accepted application instance. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedApplicationTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparseAddressPositiveOpenTargets (addressReport)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open Paper16AccessibilityMilestoneStructuralStackFrameTargetsV1 (frameTerm)
open Paper16AccessibilityMilestoneStructuralStackAdmittedTargetsV1 (admittedFrameCore)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackTargetsV2 (stackInstance)
open Paper16AccessibilityMilestoneStructuralStackTypedFrameTargetsV2 (checkedFrame)
open Paper16AccessibilityMilestoneStructuralStackMatrixFrameTargetsV2 (stackMatrixFrameSeed)
open Paper16AccessibilityMilestoneStructuralStackMatrixBoundTargetsV2 (stackMatrixSeed)

def AdmittedMatrixApplicationImageCases : Prop :=
  ∀ (scalar : Program 1) (least : Program 3) (H : Program 2)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (src dst bare dom cod fn arg q r selected : OTerm α) (goal : Formula α),
    Nonempty (Derivation B Γ (addressReport q src cod (auxiliaryTerm dom cod fn arg))) →
    Nonempty (Derivation B Γ (addressReport r dst cod selected)) →
    G B Γ (stackInstance scalar (admittedFrameCore scalar least (stackMatrixFrameSeed H)))
      (suc z) ![frameTerm src dst bare,q,r] →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (f a : OTerm β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) →
      G B Δ (checkedFrame scalar) (suc z) ![frameTerm (src.relabel j) (dst.relabel j) (bare.relabel j)] →
      G B Δ (stackMatrixSeed H) (suc f) ![bare.relabel j,z,fn.relabel j] →
      G B Δ (stackMatrixSeed H) (suc a) ![bare.relabel j,z,arg.relabel j] →
      G B Δ least (suc (selected.relabel j))
        ![dst.relabel j,cod.relabel j,auxiliaryTerm (dom.relabel j) (cod.relabel j) f a] →
      Nonempty (Derivation B Δ (goal.relabel j))) →
    Nonempty (Derivation B Γ goal)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedApplicationTargetsV1
