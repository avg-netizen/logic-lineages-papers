module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextSingletonFuelTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseAddressPositiveOpenTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralHopCarrierDefinitions

/-! The child hop uses the exact installed rawWithTarget and positive
path checker on the same body and with the same least reports. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextChildHopTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowComputabilityFormulaTargets (accepts)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseAddressPositive (addressPositive)
open NumberedWindowInternalSparseAddressSingletonTargets (singletonCertificate)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalLiteralHopCarrier (rawWithTarget)

def OpenContextChildHop : Prop :=
  ∀ (i cv tv : Program 1) (raw : Program 5) (L : Program 3)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx ty q w r a b : OTerm α),
    let path := addressPositive cv tv (rawWithTarget i cv tv raw L) L
    D B Γ (unary cv (suc z) ctx) → D B Γ (unary tv (suc z) ty) →
    D B Γ (unary i (suc z) (addressTerm ctx ty b)) →
    D B Γ (programGraph L (suc a) ![ctx,ty,q]) → D B Γ (programGraph L (suc b) ![ctx,ty,r]) →
    D B Γ (programGraph raw (suc z) ![ctx,ty,q,w,r]) →
    D B Γ (accepts path (addressTerm ctx ty a) (singletonCertificate b q w r) (addressTerm ctx ty b))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextChildHopTargetsV1
