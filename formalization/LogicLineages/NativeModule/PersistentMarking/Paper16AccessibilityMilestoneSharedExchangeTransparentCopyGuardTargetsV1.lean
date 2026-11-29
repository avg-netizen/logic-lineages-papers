module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentCopyTargetsV1

/-! The transparent Copy leaf checks the original zero-field certificate
even when called directly on a malformed tag-three payload. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentCopyGuardTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalAcceptance (branch conjunction)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowAnnotationAlgorithm (declaration)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowInternalLiteralRootDispatchNumericProof (LeafFit guard)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseTypedRawTargets (ActualRawSyntax)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (markInput labelOutput)
open Paper16AccessibilityMilestoneSharedExchangeTransparentCopyTargetsV1
  (transparentCopyCheck copyReplayPairs copyOwnerListTerm copyPayload)
open Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3 (literalMember)
open Paper16AccessibilityMilestoneWrappedJoinedCopyRankMaskTargetsV1 (copyRankSourceMember)
open SourceComputabilityFormulaSupportProof (numeral)

def guardedTransparentCopyLeaf (S : Spine.Signature) (K : List Ty) (V : Program 1)
    (old : Nat → Program 3) (tag : Nat) : Program 3 :=
  if tag = 3 then branch (copyRankSourceMember S K) (old tag)
    (conjunction (guard 3 0) (transparentCopyCheck S K V))
  else old tag

def GuardedTransparentCopyLeafFit : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (V : Program 1) (old : Nat → Program 3),
    let rules := NumberedWindowRootDispatchAlgorithm.fixed S.entries (fixed S K).window.2
    ActualRawSyntax V →
    LeafFit rules old →
    LeafFit rules (guardedTransparentCopyLeaf S K V old)

def OpenGuardedTransparentCopyLeaf : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (V : Program 1) (old : Nat → Program 3)
    (f g : Nat) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (k bs es : OTerm α),
    let source := labelOutput (numeral f) (numeral (declaration g).1) (suc k) bs es
    let target := markInput (numeral g) (copyOwnerListTerm (numeral f) k bs es (declaration g).2)
    (f,g) ∈ copyReplayPairs S K →
    D B Γ (unary (literalMember (fixed S K).window.2) (suc z) (numeral f)) →
    D B Γ (unary V (suc z) source) →
    D B Γ (unary V (suc z) target) →
    D B Γ (bit (guardedTransparentCopyLeaf S K V old 3) ![source,copyPayload,target])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentCopyGuardTargetsV1
