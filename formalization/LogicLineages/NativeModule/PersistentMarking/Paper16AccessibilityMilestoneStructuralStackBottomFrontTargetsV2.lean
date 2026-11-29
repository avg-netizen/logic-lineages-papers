module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneVariableFrontWindowTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBoundSyntaxTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverTypeLeavesTargets

/-! A transparent retained bottom case in the original seed and syntax programs. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBottomFrontTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptance (branch)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalCoverTypeLeafIntrinsicTargets (onRaw)
open NumberedWindowInternalCoverTypeLeavesTargets (typeLeafTerm)
open NumberedWindowInternalSparsePathEnvelope (applyUnary field)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalAuxWindowMemoTargets (IntrinsicWindowCalibrated)
open NumberedWindowInternalAuxWindowStepTargets (TypeGuardCalibrated)
open NumberedWindowInternalSparseAddressPositiveCalibrationTargets (ActualTypeGuard)
open NumberedWindowInternalSparseTypedRawTargets (ActualRawSyntax)
open Paper16AccessibilityMilestoneVariableFrontWindowTargetsV2 (variableWindowValue)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)

def bottomFrontWindow (T : Program 1) (B : Program 2) : Program 2 :=
  branch (onRaw (header 3 1)) B (variableWindowValue T)

def bottomSyntax (TV V : Program 1) : Program 1 :=
  branch (header 3 1) V (applyUnary TV (field 0))

def BottomFrontWindowCalibrated : Prop :=
  ∀ (s : Settings) (T : Program 1) (B : Program 2),
    TypeGuardCalibrated s T → IntrinsicWindowCalibrated s B →
    IntrinsicWindowCalibrated s (bottomFrontWindow T B)

def BottomSyntaxCalibrated : Prop :=
  ∀ (TV V : Program 1), ActualTypeGuard TV → ActualRawSyntax V → ActualRawSyntax (bottomSyntax TV V)

def OpenBottomFrontWindow : Prop :=
  ∀ (T : Program 1) (base : Program 2) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (ctx ty parsed : OTerm α),
    G B Γ parser (suc parsed) ![ctx] →
    G B Γ T (suc z) ![ty] →
    G B Γ (bottomFrontWindow T base) (suc ty) ![ctx,typeLeafTerm ty]

def OpenBottomSyntax : Prop :=
  ∀ (TV V : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ty : OTerm α),
    G B Γ TV (suc z) ![ty] → G B Γ (bottomSyntax TV V) (suc z) ![typeLeafTerm ty]

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBottomFrontTargetsV2
