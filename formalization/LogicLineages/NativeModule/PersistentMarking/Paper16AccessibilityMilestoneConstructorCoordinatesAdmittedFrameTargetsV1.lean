module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedMatrixCasesTargetsV1
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsDefinitions

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesAdmittedFrameTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalApplicationCertificateConstructors (graph3)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseAddressPositiveOpenTargets (addressReport)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneStructuralStackAdmittedTargetsV1 (admittedFrameCore)
open Paper16AccessibilityMilestoneStructuralStackFrameTargetsV1 (frameTerm)
open Paper16AccessibilityMilestoneStructuralStackMatrixBoundTargetsV2 (stackMatrixSeed)
open Paper16AccessibilityMilestoneStructuralStackMatrixFrameTargetsV2 (stackMatrixFrameSeed)
open Paper16AccessibilityMilestoneStructuralStackTargetsV2 (stackInstance)
open Paper16AccessibilityMilestoneStructuralStackTypedFrameTargetsV2 (checkedFrame)

/-- The literal admitted frame itself equates the independently parsed
coordinates of both constructor addresses. The raw image and selected
output use this same frame and one actual matrix report. -/
def AdmittedConstructorFrameImage : Prop :=
  ∀ (scalar : Program 1) (least : Program 3) (H : Program 2)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (src dst bare q r qctx rctx qty rty raw selected : OTerm α) (goal : Formula α),
    D B Γ (addressReport q qctx qty raw) → D B Γ (addressReport r rctx rty selected) →
    D B Γ (graph3 (stackInstance scalar (admittedFrameCore scalar least (stackMatrixFrameSeed H)))
      (suc z) (frameTerm src dst bare) q r) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (image : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      D B Δ (eqn (src.relabel j) (qctx.relabel j)) →
      D B Δ (eqn (dst.relabel j) (rctx.relabel j)) →
      D B Δ (eqn (qty.relabel j) (rty.relabel j)) →
      D B Δ (unary (checkedFrame scalar) (suc z) (frameTerm (src.relabel j) (dst.relabel j) (bare.relabel j))) →
      D B Δ (unary scalar (suc z) (r.relabel j)) →
      D B Δ (graph3 (stackMatrixSeed H) (suc image) (bare.relabel j) z (raw.relabel j)) →
      D B Δ (graph3 least (suc (selected.relabel j)) (dst.relabel j) (qty.relabel j) image) →
      D B Δ (goal.relabel j)) → D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesAdmittedFrameTargetsV1
