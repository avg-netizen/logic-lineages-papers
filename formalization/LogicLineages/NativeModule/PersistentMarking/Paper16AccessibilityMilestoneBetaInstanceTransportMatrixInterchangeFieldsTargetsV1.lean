module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeBinaryTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeUnaryTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroRouteTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationRawTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeFieldsTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparseFieldCell (cellGood)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationRawTargetsV1 (matrixHeaders)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroRouteTargetsV1 (MatrixNoTermHeader)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangePassTargetsV1 (MatrixInterchangeReports)

def OpenMatrixInterchangeFields : Prop :=
  ∀ (F G J L : Program 3) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (tag arity : Nat) (fields : List (OTerm α))
    (a b c e af bf cf ef d li lo ri ro : OTerm α),
    let raw := rawCons (numeral tag) (packedBody fields)
    (tag,arity) ∈ matrixHeaders → fields.length = arity →
    D B Γ (interchangeBelow F G J L raw) →
    D B Γ (interchangeBound F G J L a b c e af bf cf ef) →
    MatrixInterchangeReports true F G J L B Γ raw a b c e af bf cf ef d li lo ri ro →
    D B Γ (eqn lo ro)

def OpenMatrixInterchangeRejectedTerm : Prop :=
  ∀ (F G J L : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (raw a b c e af bf cf ef d li lo ri ro : OTerm α),
    (∀ P, MatrixNoTermHeader P B Γ raw) →
    MatrixInterchangeReports true F G J L B Γ raw a b c e af bf cf ef d li lo ri ro →
    D B Γ (eqn lo ro)

def OpenMatrixInterchangeRejectedArgs : Prop :=
  ∀ (F G J L : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (raw a b c e af bf cf ef d li lo ri ro : OTerm α),
    D B Γ (unary cellGood z raw) →
    MatrixInterchangeReports false F G J L B Γ raw a b c e af bf cf ef d li lo ri ro →
    D B Γ (eqn lo ro)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeFieldsTargetsV1
