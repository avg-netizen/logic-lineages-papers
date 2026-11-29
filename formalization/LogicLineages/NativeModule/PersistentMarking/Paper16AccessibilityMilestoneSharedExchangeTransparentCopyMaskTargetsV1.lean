module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentCopyGuardTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedCopyFrontTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCopyGuardIntroTargetsV1

/-! Supply the original physical owner and rank masks on the same
open Copy tape that the guarded transparent leaf emits. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentCopyMaskTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowAnnotationAlgorithm (declaration)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowInternalDirectTypedListTargets (parsedPayload)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneConstructorRuleRowsCopyGuardIntroTargetsV1 (MemberChecks)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput markInput)
open Paper16AccessibilityMilestoneSharedExchangeTransparentCopyGuardTargetsV1 (guardedTransparentCopyLeaf)
open Paper16AccessibilityMilestoneSharedExchangeTransparentCopyTargetsV1 (copyReplayPairs copyOwnerListTerm copyPayload)
open Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3 (literalMember)
open Paper16AccessibilityMilestoneWrappedJoinedCopyFrontTargetsV1 (copyFrontLeaf)
open Paper16AccessibilityMilestoneWrappedJoinedCopyOwnerGuardTargetsV1 (physicalCopyCheck physicalOwnerCheck)
open Paper16AccessibilityMilestoneWrappedJoinedCopyRankMaskTargetsV1 (physicalCopyRankMask)
open SourceComputabilityFormulaSupportProof (numeral)

def OpenCopyEmitterRankMask : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (f g : Nat) (B : Positive (Fin 1))
    (α : Type) (Γ : List (Formula α)) (t k bs es : OTerm α),
    let q := labelOutput (numeral f) t (suc k) bs es
    let r := markInput (numeral g) (copyOwnerListTerm (numeral f) k bs es (declaration g).2)
    (f,g) ∈ copyReplayPairs S K →
    D B Γ (unary (literalMember (fixed S K).window.2) (suc z) (numeral f)) →
    D B Γ (bit (physicalCopyRankMask S K) ![q,copyPayload,r])

def OpenCopyEmitterOwners : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (f t k bs es : OTerm α) (domains : List Nat) (goal : Formula α),
    let q := labelOutput f t (suc k) bs es
    let args := copyOwnerListTerm f k bs es domains
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (decoded : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      D B Δ (unary parsedPayload decoded (args.relabel j)) →
      MemberChecks physicalOwnerCheck B Δ decoded (q.relabel j) →
      D B Δ (goal.relabel j)) →
    D B Γ goal

def OpenCopyEmitterPhysicalMask : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (f t k bs es targetHead : OTerm α) (domains : List Nat),
    let q := labelOutput f t (suc k) bs es
    let r := markInput targetHead (copyOwnerListTerm f k bs es domains)
    D B Γ (bit physicalCopyCheck ![q,copyPayload,r])

def OpenMaskedTransparentCopyLeaf : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (V : Program 1) (old : Nat → Program 3)
    (f g : Nat) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (k bs es : OTerm α),
    let q := labelOutput (numeral f) (numeral (declaration g).1) (suc k) bs es
    let r := markInput (numeral g) (copyOwnerListTerm (numeral f) k bs es (declaration g).2)
    (f,g) ∈ copyReplayPairs S K →
    D B Γ (unary (literalMember (fixed S K).window.2) (suc z) (numeral f)) →
    D B Γ (unary V (suc z) q) → D B Γ (unary V (suc z) r) →
    D B Γ (bit (copyFrontLeaf S K (guardedTransparentCopyLeaf S K V old) 3) ![q,copyPayload,r])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentCopyMaskTargetsV1
