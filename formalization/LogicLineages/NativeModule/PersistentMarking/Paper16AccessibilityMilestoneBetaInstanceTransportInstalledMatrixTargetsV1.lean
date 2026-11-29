module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonLambdaInstanceProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralRootDispatchOpenProof

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z rawCons unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparseTypedRawTargets (ActualRawSyntax)
open NumberedWindowInternalLiteralBetaLeafProof (InstanceFit)
open NumberedWindowInternalLiteralSingletonDepthNumericProof (DepthInstanceFit zeroDepthInstance)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (ShiftHitFit singletonBound boundInstance)
open NumberedWindowInternalLiteralSingletonLambdaMachineProof (singletonLambda)
open NumberedWindowInternalLiteralSingletonShiftHitAtomsMachineProof (shiftHitLiterals)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1

def matrixFallbackAt (V : Program 1) (H : Program 2) : Program 3 :=
  singletonMatrixSeed V (shiftHitLiterals V H)

/-- The existing physical literal outer rows retain their source. The
formerly opaque fallback is the full two-coordinate matrix recursion. -/
def matrixDepthAt (V : Program 1) (H : Program 2) : Program 3 :=
  singletonLambda V (shiftHitLiterals V H)
    (singletonBound V (shiftHitLiterals V H) (matrixFallbackAt V H))

def matrixBetaAt (V : Program 1) (H : Program 2) : Program 2 :=
  zeroDepthInstance (matrixDepthAt V H)

def InstalledMatrixFits : Prop :=
  ∀ (V : Program 1) (H : Program 2), ActualRawSyntax V → ShiftHitFit H →
    DepthInstanceFit (matrixFallbackAt V H) ∧
      DepthInstanceFit (matrixDepthAt V H) ∧ InstanceFit (matrixBetaAt V H)

def OpenMatrixSeedValue : Prop :=
  ∀ (V : Program 1) (H : Program 2) (B : Positive (Fin 1))
    (α : Type) (Γ : List (Formula α)) (arg depth node out : OTerm α),
    D B Γ (unary V (suc z) arg) →
    D B Γ (unary V (suc z) node) →
    (D B Γ (programGraph (singletonMatrixSeed V H) out ![arg,depth,node]) ↔
      D B Γ (programGraph (singletonMatrixValue (boundInstance H)) out ![arg,depth,node]))

def OpenInstalledMatrixDispatch : Prop :=
  ∀ (V : Program 1) (H : Program 2) (B : Positive (Fin 1))
    (α : Type) (Γ : List (Formula α)) (tag : Nat) (fields : List (OTerm α))
    (arg depth out : OTerm α),
    let node := rawCons (numeral tag) (packedBody fields)
    tag ≠ 0 → tag ≠ 1 → tag ≠ 2 → tag ≠ 3 →
    D B Γ (unary V (suc z) arg) →
    D B Γ (unary V (suc z) node) →
    (D B Γ (programGraph (matrixDepthAt V H) out ![arg,depth,node]) ↔
      D B Γ (programGraph (singletonMatrixValue (boundInstance (shiftHitLiterals V H))) out
        ![arg,depth,node]))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixTargetsV1
