module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeCompareTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNumberedLayerTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameTargets

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeBinaryTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalCoverNumberedLayerTargets (numberedTerm)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangePassTargetsV1 (MatrixInterchangeReports)

inductive MatrixBinaryConstructor where
  | numbered
  | auxiliary
  | arguments

def binaryInterchangeKey {α : Type} (kind : MatrixBinaryConstructor)
    (h t i lhs rhs : OTerm α) : OTerm α :=
  match kind with
  | .numbered => numberedTerm h t i lhs rhs
  | .auxiliary => auxiliaryTerm h t lhs rhs
  | .arguments => rawCons lhs rhs

def binaryInterchangeTerm : MatrixBinaryConstructor → Bool
  | .arguments => false
  | _ => true

def firstInterchangeTerm : MatrixBinaryConstructor → Bool
  | .numbered => false
  | _ => true

def secondInterchangeTerm : MatrixBinaryConstructor → Bool
  | .auxiliary => true
  | _ => false

def OpenMatrixInterchangeBinary : Prop :=
  ∀ (kind : MatrixBinaryConstructor) (F G J L : Program 3) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (h t i lhs rhs a b c e af bf cf ef d li lo ri ro : OTerm α),
    let raw := binaryInterchangeKey kind h t i lhs rhs
    D B Γ (interchangeBelow F G J L raw) →
    D B Γ (interchangeBound F G J L a b c e af bf cf ef) →
    MatrixInterchangeReports (binaryInterchangeTerm kind) F G J L B Γ raw a b c e af bf cf ef d li lo ri ro →
    D B Γ (eqn lo ro)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeBinaryTargetsV1
