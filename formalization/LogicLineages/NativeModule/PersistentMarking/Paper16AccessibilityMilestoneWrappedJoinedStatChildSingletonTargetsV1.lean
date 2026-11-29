module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatChildPathTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseAddressSingletonTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralCarrierChildHopProof

/-! A physical non-Stat step of the actual wrapper supplies the original
Stat child-path program with its exact literal singleton certificate. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatChildSingletonTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseAddressSingletonTargets (singletonCertificate)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelTargetsV2 (rawRootAt)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatChildPathTargetsV1 (statChildPath)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatRawTargetsV1 (statRaw)

def OpenStatChildSingleton : Prop :=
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
    D B Γ (programGraph (statChildPath i cv tv old L) (suc z)
      ![addressTerm ctx ty a,singletonCertificate b q w r,addressTerm ctx ty b])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatChildSingletonTargetsV1
