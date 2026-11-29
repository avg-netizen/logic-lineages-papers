module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeCompareTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverLambdaLayerTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedGrammarOrdinaryOwnTargets

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeUnaryTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalCoverSelectedGrammarOrdinaryOwnTargets (ordinaryKey)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangePassTargetsV1 (MatrixInterchangeReports)

def unaryInterchangeKey {α : Type} (binder : Bool) (fixed child : OTerm α) : OTerm α :=
  if binder then lambdaTerm fixed child else ordinaryKey fixed child

def unaryInterchangeDepth {α : Type} (binder : Bool) (depth : OTerm α) : OTerm α :=
  if binder then suc depth else depth

def OpenMatrixInterchangeUnary : Prop :=
  ∀ (binder : Bool) (F G J L : Program 3) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (fixed child a b c e af bf cf ef d li lo ri ro : OTerm α),
    let raw := unaryInterchangeKey binder fixed child
    D B Γ (interchangeBelow F G J L raw) →
    D B Γ (interchangeBound F G J L a b c e af bf cf ef) →
    MatrixInterchangeReports true F G J L B Γ raw a b c e af bf cf ef d li lo ri ro →
    D B Γ (eqn lo ro)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeUnaryTargetsV1
