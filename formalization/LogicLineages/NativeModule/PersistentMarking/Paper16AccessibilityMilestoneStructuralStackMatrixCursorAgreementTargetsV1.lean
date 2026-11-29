module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixFrameTargetsV2
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenRowsProof

/-! The outer cursor and the depth-zero raw matrix have the same actual graph. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixCursorAgreementTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (boundTerm)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackCursorTargetsV1 (cursorSeed)
open Paper16AccessibilityMilestoneStructuralStackMatrixBoundTargetsV2 (stackMatrixSeed)
open Paper16AccessibilityMilestoneStructuralStackMatrixFrameTargetsV2 (stackMatrixFrameSeed)

def MatrixCursorAtLiteralBound : Prop :=
  ∀ (H : Program 2) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (entries ty index out : OTerm α),
    G B Γ (cursorSeed (stackMatrixFrameSeed H)) out ![entries,boundTerm ty index] ↔
    G B Γ (stackMatrixSeed H) (suc out) ![entries,z,boundTerm ty index]

def MatrixCursorAgreement : Prop :=
  ∀ (H : Program 2) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (entries raw out : OTerm α),
    G B Γ (cursorSeed (stackMatrixFrameSeed H)) out ![entries,raw] ↔
    G B Γ (stackMatrixSeed H) (suc out) ![entries,z,raw]

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixCursorAgreementTargetsV1
