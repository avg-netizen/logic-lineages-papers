module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalBoundDispatchTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalInnerInstanceExistsTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (singletonBound)
open Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixTargetsV1 (matrixFallbackAt)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftHit)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyTargetsV1
  (lexicalInstanceSyntax lexicalInstanceShift)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalBoundDispatchTargetsV1 (OpenLexicalPositiveRun)

def lexicalInnerInstance (F Decl TV HV : Program 1) : Program 3 :=
  let V := lexicalInstanceSyntax F Decl TV HV
  singletonBound V (lexicalInstanceShift F Decl TV HV) (matrixFallbackAt V (matrixShiftHit V))

def OpenLexicalInnerInstanceExists : Prop :=
  ∀ (F Decl TV HV : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (arg depth raw : OTerm α) (goal : Formula α),
    let V := lexicalInstanceSyntax F Decl TV HV
    D B Γ (unary V (suc z) arg) →
    D B Γ (unary V (suc z) raw) →
    OpenLexicalPositiveRun (lexicalInnerInstance F Decl TV HV) B Γ arg depth raw goal →
    D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalInnerInstanceExistsTargetsV1
