module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportRetainedTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportImageTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open ID1Completion.InternalAccessibilityRules (edge)
open ID1Completion.SourcePresentation (sourceBody)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z unary)
open NumberedWindowInternalSparseAddressPositiveOpenTargets (addressReport)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)

/-- A replayed original raw certificate creates a positive path in the
actual selected quotient, for any pair of physical instance images. -/
def InstanceImageRawEdge : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (c : Nat) (α : Type) (Γ : List (Formula α))
    (x y ctx ty before after left witness right : OTerm α),
    let B := sourceBody A.presentation c
    D B Γ (programGraph A.raw (suc z) ![ctx,ty,left,witness,right]) →
    D B Γ (programGraph A.least (suc before) ![ctx,ty,left]) →
    D B Γ (programGraph A.least (suc after) ![ctx,ty,right]) →
    D B Γ (addressReport x ctx ty before) →
    D B Γ (addressReport y ctx ty after) →
    D B Γ (unary A.contextGuard (suc z) ctx) →
    D B Γ (unary A.typeGuard (suc z) ty) →
    D B Γ (unary A.scalar (suc z) y) →
    D B Γ (edge A.presentation false c x y)

/-- If the two physical instance images coincide, their actual least
coordinates and reconstructed addresses coincide. -/
def InstanceImageEquality : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (c : Nat) (α : Type) (Γ : List (Formula α))
    (x y ctx ty before after left right : OTerm α),
    let B := sourceBody A.presentation c
    D B Γ (eqn left right) →
    D B Γ (programGraph A.least (suc before) ![ctx,ty,left]) →
    D B Γ (programGraph A.least (suc after) ![ctx,ty,right]) →
    D B Γ (addressReport x ctx ty before) →
    D B Γ (addressReport y ctx ty after) →
    D B Γ (eqn x y)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportImageTargetsV1
