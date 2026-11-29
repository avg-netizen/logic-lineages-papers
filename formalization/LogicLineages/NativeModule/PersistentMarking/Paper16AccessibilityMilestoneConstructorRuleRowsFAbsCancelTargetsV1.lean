module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsLiteralTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNumberedLayerTargets

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsCancelTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalApplicationCertificateConstructors (graph3)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCoverNumberedLayerTargets (numberedTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundInstance)
open NumberedWindowInternalSparsePathEnvelopeTargets (z suc unary)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEmptyArgsTargetsV1 (matrixArgumentValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftBound)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftTargetsV1 (zeroShiftRaw)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsLiteralTargetsV1 (shiftArgsOne)

def shiftArgsReport {α : Type} (result amount raw : OTerm α) : Formula α :=
  graph3 (matrixArgumentValue matrixShiftBound) result amount z raw

def FAbsShiftArgsOneReport : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (raw result : OTerm α),
    D B Γ (unary shiftArgsOne result raw) → D B Γ (shiftArgsReport result (suc z) raw)

def FAbsZeroArgumentColumns : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (f ty label base extras : OTerm α),
    D B Γ (zeroShiftRaw (numberedTerm f ty label base extras)) →
    D B Γ (shiftArgsReport base z base ⊓ shiftArgsReport extras z extras)

/-- Reopening the original shifted fields and cancelling at actual
depth zero yields the original numbered constructor lists on the
same singleton substitution callback used by the installed U. -/
def FAbsCancelArgumentColumns : Prop :=
  ∀ (H : Program 2) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (f ty label base extras liftedBase liftedExtras arg : OTerm α),
    D B Γ (zeroShiftRaw (numberedTerm f ty label base extras)) →
    D B Γ (unary shiftArgsOne liftedBase base) →
    D B Γ (unary shiftArgsOne liftedExtras extras) →
    D B Γ (graph3 (matrixArgumentValue (boundInstance H)) base arg z liftedBase ⊓
      graph3 (matrixArgumentValue (boundInstance H)) extras arg z liftedExtras)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsCancelTargetsV1
