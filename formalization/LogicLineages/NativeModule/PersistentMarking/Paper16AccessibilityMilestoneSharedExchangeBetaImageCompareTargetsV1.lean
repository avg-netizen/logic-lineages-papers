module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaImageRowsTargetsV1

/-! The original two positive installed beta reports and physical matrix
columns determine the exact image result in one relative scope. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaImageCompareTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundInstance)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyTargetsV1
  (lexicalInstanceSyntax lexicalInstanceShift lexicalInstanceProgram)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)

def OpenObservedBetaImageCompare : Prop :=
  ∀ (F Decl TV HV : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (outside depth inside body result newInside newBody observed right : OTerm α),
    let V := lexicalInstanceSyntax F Decl TV HV
    let M := boundInstance (lexicalInstanceShift F Decl TV HV)
    let U := lexicalInstanceProgram F Decl TV HV
    D B Γ (unary V (suc z) outside) →
    D B Γ (unary V (suc z) inside) →
    D B Γ (unary V (suc z) newInside) →
    D B Γ (programGraph U (suc result) ![inside,body]) →
    D B Γ (programGraph U (suc observed) ![newInside,newBody]) →
    D B Γ (matrixColumnReport true M outside depth inside newInside) →
    D B Γ (matrixColumnReport true M outside (suc depth) body newBody) →
    D B Γ (matrixColumnReport true M outside depth result right) →
    D B Γ (programGraph U (suc right) ![newInside,newBody])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaImageCompareTargetsV1
