module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalShiftSingletonHitTargetsV1

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalShiftSingletonBoundTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary suc z)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundInstance)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftBound)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeTargetsV1 (interchangeBound)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyTargetsV1

/-- Complete actual shift/singleton bound policy, for every literal type,
index, recursive binder and every observed output of all four matrices. -/
def OpenLexicalShiftSingletonBound : Prop :=
  ∀ (F Decl TV HV : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (arg offset step : OTerm α),
    let H := lexicalInstanceShift F Decl TV HV
    D B Γ (unary (lexicalInstanceSyntax F Decl TV HV) (suc z) arg) →
    D B Γ (interchangeBound matrixShiftBound (boundInstance H) (boundInstance H) matrixShiftBound
      step arg arg step z (OrdinaryArithmetic.addTerm offset step) offset z)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalShiftSingletonBoundTargetsV1
