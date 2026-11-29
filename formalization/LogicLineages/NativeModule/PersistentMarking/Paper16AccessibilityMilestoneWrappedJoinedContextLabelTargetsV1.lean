module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedLabelReadTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextCompareTargetsV1

/-! Same-numbered-label preservation at the two actual selected leasts. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextLabelTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalCoverNumberedLayerTargets (numberedTerm)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralBiAuxBaseWindowLiftProof (joinedBiAuxBase)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralStrictMeasuredScratchProof (measuredStrictCover)
open NumberedWindowInternalLiteralTypedMemoLeastLawsProof (memoFilteredLeast)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (Accepted labelSame)
open Paper16AccessibilityMilestoneStructuralStackExchangeInductionTargetsV1 (ExchangeImagePrograms)
open Paper16AccessibilityMilestoneStructuralStackExchangeObservedAttachTargetsV1 (structuralExchangeProgram)

def OpenContextNumberedSameLabel : Prop :=
  ∀ (s : Settings) (P : ExchangeImagePrograms) (base : Program 2) (T V TV baseM : Program 1),
    let C := measuredStrictCover V TV baseM
    let Base := joinedBiAuxBase s (structuralExchangeProgram P) base T V TV baseM
    let L := memoFilteredLeast C Base s
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
      (ctx ty q r a b head written stamp leftBase leftExtra rightBase rightExtra : OTerm α),
    D B Γ (eqn q (numberedTerm head written stamp leftBase leftExtra)) →
    D B Γ (eqn r (numberedTerm head written stamp rightBase rightExtra)) →
    D B Γ (programGraph L (suc a) ![ctx,ty,q]) →
    D B Γ (programGraph L (suc b) ![ctx,ty,r]) →
    D B Γ (Accepted labelSame (addressTerm ctx ty b) (addressTerm ctx ty a))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextLabelTargetsV1
