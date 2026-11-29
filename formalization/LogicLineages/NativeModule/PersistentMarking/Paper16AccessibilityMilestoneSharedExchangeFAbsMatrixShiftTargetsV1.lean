module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalShiftSingletonNaturalityTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsCancelTargetsV1

/-! Move the actual lexical singleton matrix through the actual unit shift
of the FAbs clause at its original binder depth. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsMatrixShiftTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundInstance)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftBound)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyTargetsV1
  (lexicalInstanceShift lexicalInstanceSyntax)

def OpenFAbsMatrixShiftReplay : Prop :=
  ∀ (F Decl TV HV : Program 1) (term : Bool) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (raw input depth shifted shiftedImage image imageShifted : OTerm α),
    let H := lexicalInstanceShift F Decl TV HV
    let M := boundInstance H
    D B Γ (unary (lexicalInstanceSyntax F Decl TV HV) (suc z) input) →
    D B Γ (matrixColumnReport term matrixShiftBound (suc z) z raw shifted) →
    D B Γ (matrixColumnReport term M input (suc depth) shifted shiftedImage) →
    D B Γ (matrixColumnReport term M input depth raw image) →
    D B Γ (matrixColumnReport term matrixShiftBound (suc z) z image imageShifted) →
    D B Γ (eqn shiftedImage imageShifted)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsMatrixShiftTargetsV1
