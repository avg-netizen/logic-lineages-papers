module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneTargetsV2
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseAddressSingletonTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeParsedEmitterObjectTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralRootDispatchOpenProof

/-! A real raw step at either representative gives one original
positive selection hop, with the actual source and target least codes. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeRawPositiveReportedTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAccessibilityRules (edge)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open ID1Completion.SourcePresentation (sourceBody)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalSparseAddressPositiveOpenTargets (addressReport)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)

def OpenActualRawPositiveReported : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (fuel : Nat) (α : Type) (Γ : List (Formula α)) (x y ctx ty q witness r a b : OTerm α),
    let B := sourceBody A.presentation fuel
    D B Γ (addressReport x ctx ty a) →
    D B Γ (addressReport y ctx ty b) →
    D B Γ (unary A.contextGuard (suc z) ctx) →
    D B Γ (unary A.typeGuard (suc z) ty) →
    D B Γ (programGraph A.raw (suc z) ![ctx,ty,q,witness,r]) →
    D B Γ (programGraph A.least (suc a) ![ctx,ty,q]) →
    D B Γ (programGraph A.least (suc b) ![ctx,ty,r]) →
    D B Γ (unary A.scalar (suc z) y) →
    D B Γ (edge A.presentation false fuel x y)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeRawPositiveReportedTargetsV1
