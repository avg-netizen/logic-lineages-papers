module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLabelStepTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeJoinedLeastTargetsV1

/-! Actual selected least and scalar for a typed Stat endpoint, including
intermediate numbered stamps. The finite type report is the one for its
original physical result type. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatSelectedTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralFiniteScalarGuardProof (finiteScalar)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open NumberedWindowInternalLiteralLeastOnFixedPointProof (WindowEndpoints)
open NumberedWindowInternalLiteralPackedLeastOnProof (packedLeastOn)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralRoundObserverTargets (Preserves)
open NumberedWindowInternalLiteralStrictMeasuredScratchProof (measuredStrictCover)
open NumberedWindowInternalLiteralTypeMembershipTargets (literalMembership)
open NumberedWindowInternalLiteralTypedMemoLeastLawsProof (memoFilteredLeast MemoSelectedReports)
open NumberedWindowInternalLiteralTypedMemoUnfoldingProof (recursiveTypedMemo)
open NumberedWindowInternalSparseCanonicalAddressThinDefinitions (addressScalar)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)

def OpenStatSelectedEndpoint : Prop :=
  ∀ (s : Settings) (base : Program 2) (T V tv M cv : Program 1) (Base : Program 4) (finite : List Nat),
    let C := measuredStrictCover V tv M
    let E := recursiveTypedMemo Base
    let Q := joinedAuxiliaryWindow s base T V tv M
    let L := memoFilteredLeast C Base s
    let i := finiteScalar (addressScalar cv tv Q L) finite
    WindowEndpoints Q E → Preserves E (packedLeastOn C E s) → MemoSelectedReports C s Base →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
      (ctx ty q : OTerm α) (goal : Formula α),
      D B Γ (unary cv (suc z) ctx) → D B Γ (unary tv (suc z) ty) →
      D B Γ (literalMembership finite ty) → D B Γ (windowAt Q ctx ty q) →
      (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (k : OTerm β),
        (∀ f ∈ Γ, f.relabel j ∈ Δ) →
        D B Δ (programGraph L (suc k) ![ctx.relabel j,ty.relabel j,q.relabel j]) →
        D B Δ (unary i (suc z) (addressTerm (ctx.relabel j) (ty.relabel j) k)) →
        D B Δ (goal.relabel j)) →
      D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatSelectedTargetsV1
