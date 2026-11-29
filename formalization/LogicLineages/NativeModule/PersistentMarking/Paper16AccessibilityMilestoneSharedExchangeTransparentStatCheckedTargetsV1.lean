module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentStatTargetsV2

/-! Retain the exact original physical reports for the enclosing masks. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentStatCheckedTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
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
  (PhysicalStatBagReads PhysicalStatBags rawStatBagsCheck)
open Paper16AccessibilityMilestoneWrappedJoinedStatMarkMaskTargetsV1 (statMarkPair rawStatMarkCheck)
open Paper16AccessibilityMilestoneWrappedJoinedStatRankTargetsV1 (statRankAgreement)
open Paper16AccessibilityMilestoneWrappedJoinedStatRemovedScanTargetsV1 (allStatRemoved)
open Paper16AccessibilityMilestoneWrappedJoinedStatShapeTargetsV1 (PhysicalStatShape rawStatShapeCheck)
open Paper16AccessibilityMilestoneSharedExchangeTransparentStatTargetsV2
open Paper16AccessibilityMilestoneWrappedJoinedStatFrontTargetsV1 (statFrontLeaf)
open Paper16AccessibilityMilestoneWrappedJoinedStatMarkMaskTargetsV1 (statMarkFrontLeaf)
open Paper16AccessibilityMilestoneWrappedJoinedStatRankTargetsV1 (statRankFrontLeaf)

structure TransparentStatReports (S : Spine.Signature) (K : List Ty) (V Decl : Program 1)
    (B : Positive (Fin 1)) {α : Type} (Γ : List (Formula α)) (q payload r : OTerm α) : Prop where
  checked : D B Γ (programGraph (transparentStatCheck S K V Decl) (suc z) ![q,payload,r])
  shape : D B Γ (programGraph rawStatShapeCheck (suc z) ![q,payload,r])
  bags : D B Γ (programGraph rawStatBagsCheck (suc z) ![q,payload,r])
  scan : D B Γ (programGraph (rawStatMarkCheck Decl) (suc z) ![q,payload,r])
  sourceMember : D B Γ (programGraph (copyRankSourceMember S K) (suc z) ![q,payload,r])
  rank : D B Γ (programGraph (statRankAgreement S K) (suc z) ![q,payload,r])

def maskedTransparentStatLeaf (S : Spine.Signature) (K : List Ty) (V Decl : Program 1)
    (old : Nat → Program 3) : Nat → Program 3 :=
  statRankFrontLeaf S K (statMarkFrontLeaf Decl (statFrontLeaf (transparentStatLeaf S K V Decl old)))

def OpenTransparentStatChecked : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (V Decl : Program 1)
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
    TransparentStatReports S K V Decl B Γ q payload r


def OpenMaskedTransparentStatLeaf : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (V Decl : Program 1) (old : Nat → Program 3)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (q payload r : OTerm α),
    TransparentStatReports S K V Decl B Γ q payload r →
    D B Γ (bit (maskedTransparentStatLeaf S K V Decl old 4) ![q,payload,r])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentStatCheckedTargetsV1
