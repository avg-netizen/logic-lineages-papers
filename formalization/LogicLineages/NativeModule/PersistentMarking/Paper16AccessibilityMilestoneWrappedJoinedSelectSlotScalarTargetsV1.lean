module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackDestinationScalarTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1

/-! Every real positive child-slot output is accepted by the original
scalar. The finite scan supplies the exact literal type and its guarded
original least supplies the real Q window and original selected result. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectSlotScalarTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralFiniteScalarGuardProof (finiteScalar)
open NumberedWindowInternalLiteralLeastOnFixedPointProof (WindowEndpoints)
open NumberedWindowInternalLiteralPackedLeastOnProof (packedLeastOn)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralRoundObserverTargets (Preserves)
open NumberedWindowInternalLiteralTypeMembershipTargets (literalMembership)
open NumberedWindowInternalLiteralTypedMemoLeastLawsProof (memoFilteredLeast MemoSelectedReports)
open NumberedWindowInternalLiteralTypedMemoUnfoldingProof (recursiveTypedMemo)
open NumberedWindowInternalSparseCanonicalAddressThinDefinitions (addressScalar)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (childAddress)
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (guardedChildLeast)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)

def OpenTypedPositiveSlotScalar : Prop :=
  ∀ (s : Settings) (cv tv : Program 1) (C Q : Program 3) (Base : Program 4) (codes : List Nat),
    let E := recursiveTypedMemo Base
    let L := memoFilteredLeast C Base s
    let i := finiteScalar (addressScalar cv tv Q L) codes
    let child := childAddress (guardedChildLeast Q L) codes
    WindowEndpoints Q E → Preserves E (packedLeastOn C E s) → MemoSelectedReports C s Base →
    (∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ty : OTerm α),
      D B Γ (literalMembership codes ty) → G B Γ tv (suc z) ![ty]) →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx raw k : OTerm α),
      G B Γ cv (suc z) ![ctx] →
      G B Γ child (suc k) ![ctx,raw] →
      G B Γ i (suc z) ![suc k]

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectSlotScalarTargetsV1
