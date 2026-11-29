module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaSingletonIndexTargetsV2

/-! Apply the original bound-branch proofs to every exact observed index region. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaSingletonRegionTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundInstance)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyTargetsV1
  (lexicalInstanceSyntax lexicalInstanceShift)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonInterchangeRunsTargetsV1 (SingletonInterchangeRuns)

def OpenLexicalSingletonRegionCompare : Prop :=
  ∀ (F Decl TV HV : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (outside inside mapped offset binder ty index first left second right : OTerm α),
    let V := lexicalInstanceSyntax F Decl TV HV
    let H := lexicalInstanceShift F Decl TV HV
    let a := OrdinaryArithmetic.addTerm offset binder
    D B Γ (unary V (suc z) outside) →
    D B Γ (unary V (suc z) inside) →
    D B Γ (unary V (suc z) mapped) →
    D B Γ (matrixColumnReport true (boundInstance H) outside offset inside mapped) →
    SingletonInterchangeRuns H B Γ outside inside mapped a (suc a) binder
      (namedTerm 1 ty index) first left second right →
    D B Γ (eqn left right)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaSingletonRegionTargetsV1
