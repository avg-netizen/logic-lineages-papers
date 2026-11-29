module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangePassTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonRunsTargetsV1

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftSingletonNonhitsTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (z)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundInstance)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftBound)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangePassTargetsV1 (MatrixInterchangeReports)

def ShiftSingletonRuns (H : Program 2) (B : Positive (Fin 1)) {α : Type} (Γ : List (Formula α))
    (arg offset step depth ty index li lo ri ro : OTerm α) : Prop :=
  MatrixInterchangeReports true matrixShiftBound (boundInstance H) (boundInstance H) matrixShiftBound B Γ
    (namedTerm 1 ty index) step arg arg step z (OrdinaryArithmetic.addTerm offset step) offset z depth li lo ri ro

/-- Both non-hit regions of the actual physical shift/singleton square,
including both sides of the recursive shift cutoff. -/
def OpenMatrixShiftSingletonNonhits : Prop :=
  ∀ (H : Program 2) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (arg offset step depth ty index li lo ri ro : OTerm α),
    ShiftSingletonRuns H B Γ arg offset step depth ty index li lo ri ro →
    (D B Γ (ltF index (OrdinaryArithmetic.addTerm offset depth)) → D B Γ (eqn lo ro)) ∧
    (D B Γ (ltF (OrdinaryArithmetic.addTerm offset depth) index) → D B Γ (eqn lo ro))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftSingletonNonhitsTargetsV1
