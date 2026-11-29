module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionConstructorsTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationRawTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionRawTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationRawTargetsV1 (matrixHeaders)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionTargetsV1

def MatrixFusionFields : Prop :=
  ∀ (F G J : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (tag arity : Nat) (fields : List (OTerm α)) (env arg pushed depth intermediate result : OTerm α),
    let raw := rawCons (numeral tag) (packedBody fields)
    (tag,arity) ∈ matrixHeaders → fields.length = arity →
    D B Γ (fusionBelowRaw F G J raw) →
    D B Γ (fusionBoundPolicy F G J env arg pushed) →
    D B Γ (fusionColumn true F G J raw env arg pushed depth intermediate result)

def MatrixFusionRawColumns : Prop :=
  ∀ (term : Bool) (F G J : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (raw env arg pushed depth intermediate result : OTerm α),
    D B Γ (fusionBelowRaw F G J raw) →
    D B Γ (fusionBoundPolicy F G J env arg pushed) →
    D B Γ (fusionColumn term F G J raw env arg pushed depth intermediate result)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionRawTargetsV1
