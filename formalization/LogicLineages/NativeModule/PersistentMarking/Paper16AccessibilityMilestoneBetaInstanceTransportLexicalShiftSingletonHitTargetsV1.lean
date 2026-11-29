module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalShiftCasesTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangePassTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalShiftSingletonHitTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary suc z)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundInstance)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftBound)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangePassTargetsV1 (MatrixInterchangeReports)

/-- Hit square for the actual singleton and shift matrices. This is the
literal hit region of the complete shift/substitution bound policy. -/
def OpenLexicalShiftSingletonHit : Prop :=
  ∀ (F Decl TV HV : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (arg offset step binder ty li lo ri ro : OTerm α),
    let H := lexicalInstanceShift F Decl TV HV
    D B Γ (unary (lexicalInstanceSyntax F Decl TV HV) (suc z) arg) →
    MatrixInterchangeReports true matrixShiftBound (boundInstance H) (boundInstance H) matrixShiftBound
      B Γ (namedTerm 1 ty (OrdinaryArithmetic.addTerm offset binder))
      step arg arg step z (OrdinaryArithmetic.addTerm offset step) offset z binder li lo ri ro →
    D B Γ (eqn lo ro)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalShiftSingletonHitTargetsV1
