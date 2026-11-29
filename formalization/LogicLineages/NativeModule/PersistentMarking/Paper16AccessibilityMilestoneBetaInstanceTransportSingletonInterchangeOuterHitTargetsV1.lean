module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonInterchangeRunsTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyTargetsV1

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonInterchangeOuterHitTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z eqn)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonInterchangeRunsTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyTargetsV1

/-- The outer-hit region for the actual lexical H'. Both shifted insertions
are produced inside the proof; no candidate shift or cancellation law is assumed. -/
def OpenLexicalSingletonInterchangeOuterHit : Prop :=
  ∀ (F Decl TV HV : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (outside inside mapped amount depth ty first left second right : OTerm α),
    D B Γ (unary (lexicalInstanceSyntax F Decl TV HV) (suc z) outside) →
    D B Γ (ltF depth (suc amount)) →
    SingletonInterchangeRuns (lexicalInstanceShift F Decl TV HV) B Γ
      outside inside mapped amount (suc amount) depth
      (namedTerm 1 ty (suc amount)) first left second right →
    D B Γ (eqn left right)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonInterchangeOuterHitTargetsV1
