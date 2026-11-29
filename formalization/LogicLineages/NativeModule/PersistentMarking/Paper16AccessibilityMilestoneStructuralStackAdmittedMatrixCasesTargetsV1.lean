module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixCursorAgreementTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseAddressPositiveOpenTargets

/-! Each admitted instance exposes the exact raw matrix output and the actual least call. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedMatrixCasesTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparseAddressPositiveOpenTargets (addressReport)
open Paper16AccessibilityMilestoneStructuralStackFrameTargetsV1 (frameTerm)
open Paper16AccessibilityMilestoneStructuralStackAdmittedTargetsV1 (admittedFrameCore)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackTargetsV2 (stackInstance)
open Paper16AccessibilityMilestoneStructuralStackTypedFrameTargetsV2 (checkedFrame)
open Paper16AccessibilityMilestoneStructuralStackMatrixFrameTargetsV2 (stackMatrixFrameSeed)
open Paper16AccessibilityMilestoneStructuralStackMatrixBoundTargetsV2 (stackMatrixSeed)

def AdmittedMatrixInstanceCases : Prop :=
  ∀ (scalar : Program 1) (least : Program 3) (H : Program 2)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (src dst bare ty q r raw selected : OTerm α) (goal : Formula α),
    Nonempty (Derivation B Γ (addressReport q src ty raw)) →
    Nonempty (Derivation B Γ (addressReport r dst ty selected)) →
    G B Γ (stackInstance scalar (admittedFrameCore scalar least (stackMatrixFrameSeed H)))
      (suc z) ![frameTerm src dst bare,q,r] →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (image : OTerm β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) →
      G B Δ (checkedFrame scalar) (suc z) ![frameTerm (src.relabel j) (dst.relabel j) (bare.relabel j)] →
      G B Δ (stackMatrixSeed H) (suc image) ![bare.relabel j,z,raw.relabel j] →
      G B Δ least (suc (selected.relabel j)) ![dst.relabel j,ty.relabel j,image] →
      Nonempty (Derivation B Δ (goal.relabel j))) →
    Nonempty (Derivation B Γ goal)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedMatrixCasesTargetsV1
