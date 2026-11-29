module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonInterchangeInnerHitTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonInterchangeOuterHitTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangePassTargetsV1

/-! Interchange the actual two lexical singleton insertions at the original
binder offsets. The transformed argument is linked by its real matrix column. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaSingletonInterchangeTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundInstance)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary suc z)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyTargetsV1
  (lexicalInstanceSyntax lexicalInstanceShift)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeTargetsV1 (interchangeBound)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangePassTargetsV1 (MatrixInterchangeReports)

def OpenLexicalSingletonTwoOrderBound : Prop :=
  ∀ (F Decl TV HV : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (outside inside mapped offset : OTerm α),
    let V := lexicalInstanceSyntax F Decl TV HV
    let M := boundInstance (lexicalInstanceShift F Decl TV HV)
    D B Γ (unary V (suc z) outside) →
    D B Γ (unary V (suc z) inside) →
    D B Γ (unary V (suc z) mapped) →
    D B Γ (matrixColumnReport true M outside offset inside mapped) →
    D B Γ (interchangeBound M M M M inside outside outside mapped z offset (suc offset) z)

def OpenLexicalSingletonTwoOrderMatrix : Prop :=
  ∀ (F Decl TV HV : Program 1) (term : Bool) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (raw outside inside mapped offset binder first left second right : OTerm α),
    let V := lexicalInstanceSyntax F Decl TV HV
    let M := boundInstance (lexicalInstanceShift F Decl TV HV)
    D B Γ (unary V (suc z) outside) →
    D B Γ (unary V (suc z) inside) →
    D B Γ (unary V (suc z) mapped) →
    D B Γ (matrixColumnReport true M outside offset inside mapped) →
    MatrixInterchangeReports term M M M M B Γ raw inside outside outside mapped z offset (suc offset) z
      binder first left second right →
    D B Γ (eqn left right)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaSingletonInterchangeTargetsV1
