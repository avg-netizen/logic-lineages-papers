module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangePassTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeCompareTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeTargetsV1 (matrixPass)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangePassTargetsV1 (MatrixInterchangeReports)

def MatrixPassRetape : Prop :=
  ∀ (term : Bool) (F : Program 3) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (input base depth raw moved out : OTerm α),
    D B Γ (eqn raw moved) →
    D B Γ (matrixPass term F input base depth raw out) →
    D B Γ (matrixPass term F input base depth moved out)

def MatrixPassUnique : Prop :=
  ∀ (term : Bool) (F : Program 3) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (input base depth raw x y : OTerm α),
    D B Γ (matrixPass term F input base depth raw x) →
    D B Γ (matrixPass term F input base depth raw y) →
    D B Γ (eqn x y)

def MatrixInterchangeCompare : Prop :=
  ∀ (term : Bool) (F G J L : Program 3) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (raw a b c e af bf cf ef d li lo ri ro cli clo cri cro : OTerm α),
    MatrixInterchangeReports term F G J L B Γ raw a b c e af bf cf ef d li lo ri ro →
    MatrixInterchangeReports term F G J L B Γ raw a b c e af bf cf ef d cli clo cri cro →
    D B Γ (eqn clo cro) →
    D B Γ (eqn lo ro)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeCompareTargetsV1
