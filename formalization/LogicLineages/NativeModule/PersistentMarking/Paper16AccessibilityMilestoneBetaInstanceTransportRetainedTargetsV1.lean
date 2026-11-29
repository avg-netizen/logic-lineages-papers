module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLambdaChildRawRebuildProof

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportRetainedTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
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
open NumberedWindowInternalSparseRawRun (ownRun)
open NumberedWindowInternalLiteralRootDispatchNumericProof (root)
open NumberedWindowInternalLiteralAuxRootLeaf (leafAtAuxiliary)
open NumberedWindowInternalLiteralAtomicTickNumericProof (atomicRoot)
open NumberedWindowInternalLiteralLambdaFrameProof (lambdaFallback)
open NumberedWindowInternalLiteralLambdaContextOwnRunProof (fullLambdaFallback)
open NumberedWindowInternalLiteralJoinedRawFunctionLiftProof (selectedJoinedRaw)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)

/-- When the actual installed singleton retains both raw child bodies,
transport their genuine original body step in the outer type fiber.
The same own-run witness is checked at the actual original result
representatives and produces a genuine positive path. -/
def RetainedBodyInstanceStep : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (s : Settings) (base : Program 2) (T V baseM : Program 1) (U : Program 2)
    (leaf : Nat → Program 3) (other : Program 3),
    let Q := joinedAuxiliaryWindow s base T V A.typeGuard baseM
    let P := atomicRoot (root (leafAtAuxiliary leaf))
    A.raw = selectedJoinedRaw s base T V A.typeGuard baseM leaf (lambdaFallback other) →
    ∀ (c : Nat) (α : Type) (Γ : List (Formula α))
      (x y ctx ty before after a w b arg left right : OTerm α),
    let B := sourceBody A.presentation c
    D B Γ (bit (ownRun P (fullLambdaFallback other)) ![a,w,b]) →
    D B Γ (programGraph U (suc a) ![arg,a]) →
    D B Γ (programGraph U (suc b) ![arg,b]) →
    D B Γ (programGraph U (suc left) ![arg,a]) →
    D B Γ (programGraph U (suc right) ![arg,b]) →
    D B Γ (windowAt Q ctx ty a) →
    D B Γ (windowAt Q ctx ty b) →
    D B Γ (programGraph A.least (suc before) ![ctx,ty,left]) →
    D B Γ (programGraph A.least (suc after) ![ctx,ty,right]) →
    D B Γ (addressReport x ctx ty before) → D B Γ (addressReport y ctx ty after) →
    D B Γ (unary A.contextGuard (suc z) ctx) → D B Γ (unary A.typeGuard (suc z) ty) →
    D B Γ (unary A.scalar (suc z) y) →
    D B Γ (edge A.presentation false c x y)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportRetainedTargetsV1

