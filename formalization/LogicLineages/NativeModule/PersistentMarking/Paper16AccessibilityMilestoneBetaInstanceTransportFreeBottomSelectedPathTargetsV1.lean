module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportFreeBottomDispatchTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSourceFrontTargetsV2
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralBetaLeafProof
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportRetainedTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportFreeBottomSelectedPathTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAccessibilityRules (edge)
open ID1Completion.SourcePresentation (sourceBody)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z unary)
open NumberedWindowInternalSparseAddressPositiveOpenTargets (addressReport)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalLiteralAtomicRawShapeProof (freeTerm bottomTerm)
open NumberedWindowInternalLiteralLambdaFrameProof (lambdaFallback)
open NumberedWindowInternalLiteralJoinedRawFunctionLiftProof (selectedJoinedRaw)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headFrontLeaf)
open NumberedWindowInternalLiteralBetaLeafProof (withBetaLeaf)
open Paper16AccessibilityMilestoneBetaInstanceTransportFreeBottomTargetsV2

/-- An actual typed free variable has a positive raw path to its bottom
on the literal selected window whose tag-seven leaf checks that step. -/
def SelectedFreeBottomPositive : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (s : Settings) (base U : Program 2) (T V baseM rawType : Program 1)
    (leaves : Nat → Program 3) (other : Program 3),
    let Q := joinedAuxiliaryWindow s base T V A.typeGuard baseM
    let leaf := withBetaLeaf (NumberedWindowInternalLiteralNormalizedAuxSyntaxProof.unitAuxSyntax V A.typeGuard) U
      (headFrontLeaf (freeBottomFront rawType leaves))
    A.raw = selectedJoinedRaw s base T V A.typeGuard baseM leaf (lambdaFallback other) →
    ∀ (c : Nat) (α : Type) (Γ : List (Formula α)) (x y ctx ty n before after : OTerm α),
    let B := sourceBody A.presentation c
    let a := freeTerm ty n
    let b := bottomTerm ty
    D B Γ (unary rawType (suc z) ty) →
    D B Γ (windowAt Q ctx ty a) →
    D B Γ (windowAt Q ctx ty b) →
    D B Γ (programGraph A.least (suc before) ![ctx,ty,a]) →
    D B Γ (programGraph A.least (suc after) ![ctx,ty,b]) →
    D B Γ (addressReport x ctx ty before) →
    D B Γ (addressReport y ctx ty after) →
    D B Γ (unary A.contextGuard (suc z) ctx) →
    D B Γ (unary A.typeGuard (suc z) ty) →
    D B Γ (unary A.scalar (suc z) y) →
    D B Γ (edge A.presentation false c x y)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportFreeBottomSelectedPathTargetsV1
