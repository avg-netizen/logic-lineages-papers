module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentCopyTypedTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedRootLeafTargetsV1

/-! Read the genuine finite Copy pair and the exact emitted target
from a positive certificate of the original typed raw checker. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeCopyRootReadTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowAnnotationAlgorithm (declaration)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralAuxRootLeaf (leafAtAuxiliary)
open NumberedWindowInternalLiteralBetaLeafProof (withBetaLeaf)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawInstallationTargetsV1 (typedStrictDualRaw)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsClosedFrontTargetsV1 (fAbsClosedFrontLeaf)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput markInput)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkTargetsV1 (labelFrontLeaf)
open Paper16AccessibilityMilestoneSharedExchangeTransparentCopyGuardTargetsV1 (guardedTransparentCopyLeaf)
open Paper16AccessibilityMilestoneSharedExchangeTransparentCopyTargetsV1
  (copyPayload copyReplayPairs copyOwnerListTerm transparentCopyCheck)
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headFrontLeaf)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneWrappedJoinedCopyFrontTargetsV1 (copyFrontLeaf)
open Paper16AccessibilityMilestoneWrappedJoinedCopyOwnerGuardTargetsV1 (physicalCopyCheck)
open Paper16AccessibilityMilestoneWrappedJoinedCopyRankMaskTargetsV1 (copyRankSourceMember)
open SourceComputabilityFormulaSupportProof (numeral)

def OpenTransparentCopyCoreFields : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (V : Program 1) (B : Positive (Fin 1))
    (α : Type) (Γ : List (Formula α)) (head ty k bs es payload r : OTerm α) (goal : Formula α),
    let q := labelOutput head ty (suc k) bs es
    D B Γ (bit (transparentCopyCheck S K V) ![q,payload,r]) →
    (∀ f g : Nat, (f,g) ∈ copyReplayPairs S K →
      ∀ Δ : List (Formula α), (∀ p ∈ Γ, p ∈ Δ) →
      D B Δ (eqn q (labelOutput (numeral f) (numeral (declaration g).1) (suc k) bs es)) →
      D B Δ (eqn r (markInput (numeral g) (copyOwnerListTerm (numeral f) k bs es (declaration g).2))) →
      D B Δ goal) →
    D B Γ goal

def OpenTransparentCopyRawBranch : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (C : Program 3) (s : Settings) (Ann V rawT T : Program 1)
    (U rawBase base : Program 2) (origin leaves : Nat → Program 3),
    leaves 3 = copyFrontLeaf S K (guardedTransparentCopyLeaf S K V origin) 3 →
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx ty q w r : OTerm α),
    let leaf := withBetaLeaf V U (headFrontLeaf (fAbsClosedFrontLeaf V (labelFrontLeaf (leafAtAuxiliary leaves))))
    let raw := typedStrictDualRaw C s leaf Ann rawBase base rawT V T
    D B Γ (eqn w (rootWitnessTerm copyPayload)) →
    G B Γ raw (suc z) ![ctx,ty,q,w,r] →
    D B Γ (bit physicalCopyCheck ![q,copyPayload,r]) ∧
    (D B Γ (bit (copyRankSourceMember S K) ![q,copyPayload,r]) →
      D B Γ (bit (transparentCopyCheck S K V) ![q,copyPayload,r]))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeCopyRootReadTargetsV1
