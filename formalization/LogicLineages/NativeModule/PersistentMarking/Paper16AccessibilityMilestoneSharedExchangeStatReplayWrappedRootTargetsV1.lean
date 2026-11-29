module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatTypedRootReportsTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentStatCheckedTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedBodyReattachTargetsV2

/-! The newly emitted physical Stat certificate reattaches through the
actual original wrapped root checker at the same body. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatReplayWrappedRootTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralAuxRootLeaf (leafAtAuxiliary)
open NumberedWindowInternalLiteralBetaLeafProof (withBetaLeaf)
open NumberedWindowInternalLiteralCoveredMemo (coveredMemoWindow)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralStrictSealedWindowProof (strictSealedWindow)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (Accepted)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (headRank)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawInstallationTargetsV1 (typedStrictDualRaw)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsClosedFrontTargetsV1 (fAbsClosedFrontLeaf)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkTargetsV1 (labelFrontLeaf)
open Paper16AccessibilityMilestoneSharedExchangeStatReplayPayloadTargetsV1 (statReplayPart statReplayPayload)
open Paper16AccessibilityMilestoneSharedExchangeTransparentLabelTargetsV1 (LabelEndpointReports)
open Paper16AccessibilityMilestoneSharedExchangeTransparentStatCheckedTargetsV1 (maskedTransparentStatLeaf)
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headFrontLeaf)
open Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3 (literalMember)
open Paper16AccessibilityMilestoneWrappedJoinedBodyReattachTargetsV2 (StatRootAt)
open Paper16AccessibilityMilestoneWrappedJoinedStatBagsTargetsV1 (PhysicalStatBagReads PhysicalStatBags)
open Paper16AccessibilityMilestoneWrappedJoinedStatMarkMaskTargetsV1 (statMarkPair)
open Paper16AccessibilityMilestoneWrappedJoinedStatRemovedScanTargetsV1 (allStatRemoved)
open Paper16AccessibilityMilestoneWrappedJoinedStatShapeTargetsV1 (PhysicalStatShape)

def OpenStatReplayWrappedRoot : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (s : Settings) (C : Program 3) (Ann V Decl rawT T : Program 1)
    (U rawBase base : Program 2) (leaves origin : Nat → Program 3) (wrapped : Program 5),
    let leaf := withBetaLeaf V U (headFrontLeaf (fAbsClosedFrontLeaf V (labelFrontLeaf (leafAtAuxiliary leaves))))
    let old := typedStrictDualRaw C s leaf Ann rawBase base rawT V T
    leaves 4 = maskedTransparentStatLeaf S K V Decl origin 4 →
    ∀ (B : Positive (Fin 1)), StatRootAt B old wrapped leaf →
    ∀ (α : Type) (Γ : List (Formula α))
      (ctx ty q r f ann label bs es g args kept removed added src dst ks rs ads left right
        sourceRank targetRank : OTerm α),
      let part := statReplayPart kept removed added
      let payload := statReplayPayload kept removed added
      LabelEndpointReports B Γ V (coveredMemoWindow C s rawBase rawT V) (strictSealedWindow C s base T)
        ctx ty q r →
      PhysicalStatShape B Γ q payload r f ann label bs es g args part kept removed added →
      D B Γ (unary (literalMember (NumberedWindowArithmeticScalarTargets.fixed S K).window.2) (suc z) f) →
      D B Γ (unary (literalMember (NumberedWindowArithmeticScalarTargets.fixed S K).window.2) (suc z) g) →
      D B Γ (unary Decl ann g) →
      D B Γ (unary (headRank S K) sourceRank (addressTerm z z q)) →
      D B Γ (unary (headRank S K) targetRank (addressTerm z z r)) →
      D B Γ (Accepted equalityTest targetRank sourceRank) →
      D B Γ (unary parser (suc ks) kept) →
      D B Γ (unary parser (suc rs) removed) →
      D B Γ (unary parser (suc ads) added) →
      PhysicalStatBagReads B Γ bs args kept removed added src dst ks rs ads left right →
      PhysicalStatBags B Γ src dst rs left right →
      D B Γ (programGraph (allStatRemoved (statMarkPair Decl)) (suc z) ![ads,rs]) →
      D B Γ (programGraph wrapped (suc z) ![ctx,ty,q,rootWitnessTerm payload,r])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatReplayWrappedRootTargetsV1
