module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatMarkMaskTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatRankTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseTypedRawTargets

/-! The original Stat leaf keeps its all-input fallback. The positive
branch checks an actual well-formed physical certificate at both endpoints. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentStatTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch conjunction constantZero)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram List.Vector
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralRootDispatchNumericProof (LeafFit guard)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseRawFunctionFrame (onRaw frameSlot)
open NumberedWindowInternalSparseTypedRawTargets (ActualRawSyntax)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (Accepted)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (headRank)
open Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3 (literalMember)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (DeclarationTypeFit)
open Paper16AccessibilityMilestoneWrappedJoinedCopyRankMaskTargetsV1 (copyRankSourceMember)
open Paper16AccessibilityMilestoneWrappedJoinedStatBagsTargetsV1
  (PhysicalStatBagReads PhysicalStatBags statPartitionField rawStatBagsCheck)
open Paper16AccessibilityMilestoneWrappedJoinedStatMarkMaskTargetsV1 (statMarkPair rawStatMarkCheck)
open Paper16AccessibilityMilestoneWrappedJoinedStatRankTargetsV1 (statRankAgreement)
open Paper16AccessibilityMilestoneWrappedJoinedStatRemovedScanTargetsV1 (allStatRemoved)
open Paper16AccessibilityMilestoneWrappedJoinedStatShapeTargetsV1 (PhysicalStatShape rawStatShapeCheck)

def statReplayParser (i : Fin 3) : Program 3 :=
  branch (.composition parser ![statPartitionField i]) (constantZero 3) (literal 3 1)

def statReplayTargetMember (S : Spine.Signature) (K : List Ty) : Program 3 :=
  .composition (literalMember (fixed S K).window.2) ![frameSlot 0 2]

def statReplayResult (Decl : Program 1) : Program 3 :=
  .composition equalityTest ![frameSlot 1 0,(.composition Decl ![frameSlot 0 2])]

def transparentStatCheck (S : Spine.Signature) (K : List Ty) (V Decl : Program 1) : Program 3 :=
  conjunction (guard 4 1)
    (conjunction (onRaw V 0) (conjunction (onRaw V 2)
      (conjunction rawStatShapeCheck
        (conjunction (copyRankSourceMember S K)
          (conjunction (statReplayTargetMember S K)
            (conjunction (statReplayResult Decl)
              (conjunction (statRankAgreement S K)
                (conjunction (statReplayParser 0)
                  (conjunction (statReplayParser 1)
                    (conjunction (statReplayParser 2)
                      (conjunction rawStatBagsCheck (rawStatMarkCheck Decl))))))))))))

def transparentStatLeaf (S : Spine.Signature) (K : List Ty) (V Decl : Program 1)
    (old : Nat → Program 3) (tag : Nat) : Program 3 :=
  if tag = 4 then branch (transparentStatCheck S K V Decl) (old tag) (literal 3 1) else old tag

def TransparentStatLeafFit : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (V Decl : Program 1) (old : Nat → Program 3),
    let rules := NumberedWindowRootDispatchAlgorithm.fixed S.entries (fixed S K).window.2
    ActualRawSyntax V → DeclarationTypeFit Decl →
    LeafFit rules old → LeafFit rules (transparentStatLeaf S K V Decl old)

def OpenTransparentStatLeaf : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (V Decl : Program 1) (old : Nat → Program 3)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (q payload r f ann label base extras g target part kept removed added
      src dst ks rs ads left right sourceRank targetRank : OTerm α),
    PhysicalStatShape B Γ q payload r f ann label base extras g target part kept removed added →
    D B Γ (unary V (suc z) q) → D B Γ (unary V (suc z) r) →
    D B Γ (unary (literalMember (fixed S K).window.2) (suc z) f) →
    D B Γ (unary (literalMember (fixed S K).window.2) (suc z) g) →
    D B Γ (unary Decl ann g) →
    D B Γ (unary (headRank S K) sourceRank (addressTerm z z q)) →
    D B Γ (unary (headRank S K) targetRank (addressTerm z z r)) →
    D B Γ (Accepted equalityTest targetRank sourceRank) →
    D B Γ (unary parser (suc ks) kept) →
    D B Γ (unary parser (suc rs) removed) →
    D B Γ (unary parser (suc ads) added) →
    PhysicalStatBagReads B Γ base target kept removed added src dst ks rs ads left right →
    PhysicalStatBags B Γ src dst rs left right →
    D B Γ (programGraph (allStatRemoved (statMarkPair Decl)) (suc z) ![ads,rs]) →
    D B Γ (bit (transparentStatLeaf S K V Decl old 4) ![q,payload,r])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentStatTargetsV2
