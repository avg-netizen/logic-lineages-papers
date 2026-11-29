module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNumberedLayerTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNamedLeavesTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverLambdaLayerTargets

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionConstructorsTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalCoverNumberedLayerTargets (numberedTerm)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionTargetsV1

def MatrixFusionCons : Prop :=
  ∀ (F G J : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (head tail env arg pushed depth intermediate result : OTerm α),
    let raw := rawCons head tail
    D B Γ (fusionBelowRaw F G J raw) →
    D B Γ (fusionBoundPolicy F G J env arg pushed) →
    D B Γ (fusionColumn false F G J raw env arg pushed depth intermediate result)

def MatrixFusionOrdinary : Prop :=
  ∀ (F G J : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (head args env arg pushed depth intermediate result : OTerm α),
    let raw := namedTerm 4 head args
    D B Γ (fusionBelowRaw F G J raw) →
    D B Γ (fusionBoundPolicy F G J env arg pushed) →
    D B Γ (fusionColumn true F G J raw env arg pushed depth intermediate result)

def MatrixFusionNumbered : Prop :=
  ∀ (F G J : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (head ty ident left right env arg pushed depth intermediate result : OTerm α),
    let raw := numberedTerm head ty ident left right
    D B Γ (fusionBelowRaw F G J raw) →
    D B Γ (fusionBoundPolicy F G J env arg pushed) →
    D B Γ (fusionColumn true F G J raw env arg pushed depth intermediate result)

def MatrixFusionApplication : Prop :=
  ∀ (F G J : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (dom cod fn parameter env arg pushed depth intermediate result : OTerm α),
    let raw := auxiliaryTerm dom cod fn parameter
    D B Γ (fusionBelowRaw F G J raw) →
    D B Γ (fusionBoundPolicy F G J env arg pushed) →
    D B Γ (fusionColumn true F G J raw env arg pushed depth intermediate result)

def MatrixFusionLambda : Prop :=
  ∀ (F G J : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (dom body env arg pushed depth intermediate result : OTerm α),
    let raw := lambdaTerm dom body
    D B Γ (fusionBelowRaw F G J raw) →
    D B Γ (fusionBoundPolicy F G J env arg pushed) →
    D B Γ (fusionColumn true F G J raw env arg pushed depth intermediate result)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionConstructorsTargetsV1
