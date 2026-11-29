module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportFreeBottomTargetsV2
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLambdaChildRawRebuildProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawRunRootTargets

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportFreeBottomDispatchTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z unary)
open NumberedWindowInternalLiteralAtomicRawShapeProof (freeTerm bottomTerm)
open NumberedWindowInternalLiteralAtomicTickNumericProof (atomicRoot)
open NumberedWindowInternalLiteralRootDispatchNumericProof (root)
open NumberedWindowInternalLiteralAuxRootLeaf (leafAtAuxiliary)
open NumberedWindowInternalLiteralLambdaContextOwnRunProof (fullLambdaFallback)
open NumberedWindowInternalSparseRawRun (ownRun)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open Paper16AccessibilityMilestoneBetaInstanceTransportFreeBottomTargetsV2

/-- The original free-to-bottom root dispatch accepts when its actual
tag-seven leaf reports success. -/
def FreeBottomDispatch : Prop :=
  ∀ (leaf : Nat → Program 3) (other : Program 3)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ty n : OTerm α),
    let P := atomicRoot (root (leafAtAuxiliary leaf))
    D B Γ (bit (leaf 7) ![freeTerm ty n,freeBottomPayload,bottomTerm ty]) →
    D B Γ (bit (ownRun P (fullLambdaFallback other))
      ![freeTerm ty n,rootWitnessTerm freeBottomPayload,bottomTerm ty])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportFreeBottomDispatchTargetsV1
