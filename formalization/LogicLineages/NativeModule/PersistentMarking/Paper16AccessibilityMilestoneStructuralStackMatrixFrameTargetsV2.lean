module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixBoundTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackValidatedPushTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypedContextMemoProof

/-! The recursive matrix's zero-depth raw result feeds the original
addressed stack, keeping the original bound cursor branch. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixFrameTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalChosenAuxMeasureCombine (callOne)
open NumberedWindowInternalLiteralTypedContextMemoProof (selectedContextMemo)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundShape)
open NumberedWindowInternalSparseFieldCell (cellHead)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackCursorTargetsV1 (cursorSeed)
open Paper16AccessibilityMilestoneStructuralStackMatrixBoundTargetsV2 (stackMatrixStage stackMatrixSeed)
open Paper16AccessibilityMilestoneStructuralStackValidatedPushTargetsV1 (validatedStack)

def stackMatrixRaw (H : Program 2) : Program 3 :=
  callOne cellHead (selectedContextMemo (stackMatrixStage H))

def stackMatrixFrameSeed (H : Program 2) : Program 2 :=
  .composition (stackMatrixRaw H) ![.projection 0,constantZero 2,.projection 1]

def matrixValidatedStack (scalar cv : Program 1) (least : Program 3) (H : Program 2)
    (head : Program 1) (argument : Program 2) :=
  validatedStack scalar cv least (stackMatrixFrameSeed H) head argument

def StackMatrixFrameRaw : Prop :=
  ∀ (H : Program 2) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (entries raw result : OTerm α),
    G B Γ (stackMatrixFrameSeed H) result ![entries,raw] ↔
      G B Γ (stackMatrixSeed H) (suc result) ![entries,z,raw]

def StackMatrixFrameNonbound : Prop :=
  ∀ (H : Program 2) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (entries raw result : OTerm α),
    G B Γ boundShape z ![raw] →
    (G B Γ (cursorSeed (stackMatrixFrameSeed H)) result ![entries,raw] ↔
      G B Γ (stackMatrixSeed H) (suc result) ![entries,z,raw])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixFrameTargetsV2

