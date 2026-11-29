module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierShapeTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypedMemoLeastLawsProof

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMappedHeadTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open SourceComputabilityFormulaSupportProof (numeral)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralTypedMemoLeastLawsProof (memoFilteredLeast)
open NumberedWindowInternalNeutralFactsTargets (D atom)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalSparseAddressPositiveOpenTargets (addressReport)
open NumberedWindowInternalSparseFieldCell (cellHead)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc unary)
open NumberedWindowScalarAlgorithm (Settings)
open Paper16AccessibilityMilestoneCarrierShapeTargetsV2 (CarrierShapeCases)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (constructorHead)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (carrierOn)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)

/-- A mapped physical constructor seed remains a constructor at its
actual selected least and canonical address on the same A. -/
def MappedConstructorHead : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (s : Settings) (C Q : Program 3) (Base : Program 4) (c : Nat),
    A.least = memoFilteredLeast C Base s → CarrierShapeCases A c Q →
    ∀ (α : Type) (Γ : List (Formula α)) (y ctx ty raw chosen : OTerm α) (tag : Nat),
      tag = 4 ∨ tag = 5 →
      D A.presentation c Γ (unary cellHead (numeral tag) raw) →
      D A.presentation c Γ (programGraph A.least (suc chosen) ![ctx,ty,raw]) →
      D A.presentation c Γ (addressReport y ctx ty chosen) →
      D A.presentation c Γ (carrierOn A c y) →
      D A.presentation c Γ (atom constructorHead y)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMappedHeadTargetsV1
