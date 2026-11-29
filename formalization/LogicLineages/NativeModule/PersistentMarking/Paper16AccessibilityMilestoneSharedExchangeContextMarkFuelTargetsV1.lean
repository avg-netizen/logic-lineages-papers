module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextLeafFuelTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeLabelRootReadTargetsV1

/-! The actual Mark leaf certifies its stamp in the actual target tape,
which pays the original Mark witness bound. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextMarkFuelTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralAuxRootLeaf (leafAtAuxiliary)
open NumberedWindowInternalLiteralBetaLeafProof (withBetaLeaf)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelTargetsV1 (wrappedFuelLoop)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawInstallationTargetsV1 (typedStrictDualRaw)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsClosedFrontTargetsV1 (fAbsClosedFrontLeaf)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (forwardLabelLeaf markPayload)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkTargetsV1 (labelFrontLeaf)
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headFrontLeaf)

def OpenContextTypedMarkFuel : Prop :=
  ∀ (C : Program 3) (s : Settings) (Ann Va Decl rawT T : Program 1)
    (U rawBase base : Program 2) (origin leaves : Nat → Program 3),
    let leaf := withBetaLeaf Va U (headFrontLeaf (fAbsClosedFrontLeaf Va (labelFrontLeaf (leafAtAuxiliary leaves))))
    let old := typedStrictDualRaw C s leaf Ann rawBase base rawT Va T
    leaves 0 = forwardLabelLeaf Va Decl origin 0 →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
      (ctx ty q w r n cap bound stamp : OTerm α),
    D B Γ (programGraph old (suc z) ![ctx,ty,q,w,r]) →
    D B Γ (eqn w (rootWitnessTerm (markPayload stamp))) →
    D B Γ (ltF r (suc n)) → D B Γ (ltF n (suc cap)) →
    D B Γ (programGraph wrappedFuelLoop bound ![n,cap]) → D B Γ (ltF w (suc bound))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextMarkFuelTargetsV1
