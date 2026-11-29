module

public import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathAdvanceTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralHopCarrierDefinitions

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatChildPathTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseAddressSingletonTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralCarrierChildHopProof

/-! Retain the actual selected raw call and both original least calls for one literal Stat child hop. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatChildCallsTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open NumberedWindowInternalLiteralHopCarrier (rawWithTarget)
open NumberedWindowInternalSparsePathAdvanceTargets (actualCalls)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatChildPathTargetsV1 (nonStatRaw)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseAddressSingletonTargets (singletonCertificate)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelTargetsV2 (rawRootAt)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatChildPathTargetsV1 (statChildPath)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatRawTargetsV1 (statRaw)

def OpenStatChildCalls : Prop :=
  ∀ (i cv tv : Program 1) (test old : Program 5) (L : Program 3)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx ty q w r a b : OTerm α),
    D B Γ (unary cv (suc z) ctx) →
    D B Γ (unary tv (suc z) ty) →
    D B Γ (unary i (suc z) (addressTerm ctx ty b)) →
    D B Γ (programGraph L (suc a) ![ctx,ty,q]) →
    D B Γ (programGraph L (suc b) ![ctx,ty,r]) →
    D B Γ (programGraph (rawRootAt 4 1) z ![ctx,ty,q,w,r]) →
    D B Γ (programGraph (statRaw cv tv test old) (suc z) ![ctx,ty,q,w,r]) →
    D B Γ (actualCalls (rawWithTarget i cv tv (nonStatRaw old) L) L ctx ty a b q w r)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatChildCallsTargetsV2
