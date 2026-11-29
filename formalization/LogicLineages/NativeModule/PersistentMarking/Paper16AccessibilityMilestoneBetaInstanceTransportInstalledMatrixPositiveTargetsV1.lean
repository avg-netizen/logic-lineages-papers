module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierShapeTargetsV2

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixPositiveTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z unary)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundInstance singletonBound)
open NumberedWindowInternalLiteralSingletonShiftHitAtomsMachineProof (shiftHitLiterals)
open Paper16AccessibilityMilestoneCarrierShapeTargetsV2 (HeaderedSyntaxLeaf)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1 (singletonMatrixValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixTargetsV1

def MatrixInnerPositive : Prop :=
  ∀ (V : Program 1) (H : Program 2), HeaderedSyntaxLeaf V →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (a d q r : OTerm α),
    let K := shiftHitLiterals V H
    D B Γ (unary V (suc z) a) →
    D B Γ (unary V (suc z) q) →
    D B Γ (programGraph (singletonBound V K (matrixFallbackAt V H)) (suc r) ![a,d,q]) →
    D B Γ (programGraph (singletonMatrixValue (boundInstance K)) (suc r) ![a,d,q])

/-- Every successful installed beta graph uses the expected original
matrix at literal zero depth, including its written outer lambda row. -/
def InstalledMatrixPositive : Prop :=
  ∀ (V : Program 1) (H : Program 2), HeaderedSyntaxLeaf V →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (a q r : OTerm α),
    D B Γ (programGraph (matrixBetaAt V H) (suc r) ![a,q]) →
    D B Γ (programGraph (singletonMatrixValue (boundInstance (shiftHitLiterals V H)))
      (suc r) ![a,z,q])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixPositiveTargetsV1
