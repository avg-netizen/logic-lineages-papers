module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedCopyRankMaskTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatFrontTargetsV1
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestDefinitions

/-! Exact rule-4 physical rank agreement. The original all-input
calibration retains the source-outside-table fallback. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatRankTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch conjunction)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram List.Vector
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralAuxRootLeaf (leafAtAuxiliary)
open NumberedWindowInternalLiteralRootDispatchNumericProof (LeafFit)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowRootDispatchAlgorithm (fixed parts)
open NumberedWindowStatRootAlgorithm (stat)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (Accepted)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (headRank)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput markInput)
open Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3 (literalMember)
open Paper16AccessibilityMilestoneWrappedJoinedCopyRankMaskTargetsV1 (copyRankSourceMember copyEndpointRank)

def statRankAgreement (S : Spine.Signature) (K : List Ty) : Program 3 :=
  .composition equalityTest ![copyEndpointRank S K 2,copyEndpointRank S K 0]

def physicalStatRankMask (S : Spine.Signature) (K : List Ty) : Program 3 :=
  branch (copyRankSourceMember S K) (literal 3 1) (statRankAgreement S K)

def statRankFrontLeaf (S : Spine.Signature) (K : List Ty) (old : Nat → Program 3) (tag : Nat) : Program 3 :=
  if tag = 4 then conjunction (old tag) (physicalStatRankMask S K) else old tag

def StatPhysicalRankMaskNumeric : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (q payload r part : Nat),
    stat S.entries (NumberedWindowArithmeticScalarTargets.fixed S K).window.2 part q r = true →
    evaluate (physicalStatRankMask S K) (q ::ᵥ payload ::ᵥ r ::ᵥ nil) = 1

def StatRankFrontLeafFit : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (old : Nat → Program 3),
    let rules := NumberedWindowRootDispatchAlgorithm.fixed S.entries
      (NumberedWindowArithmeticScalarTargets.fixed S K).window.2
    LeafFit rules old → LeafFit rules (statRankFrontLeaf S K old)

def OpenAuxStatRankFront : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (old : Nat → Program 3)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (q payload r : OTerm α),
    D B Γ (bit (leafAtAuxiliary (statRankFrontLeaf S K old) 4) ![q,payload,r]) →
    D B Γ (bit (leafAtAuxiliary old 4) ![q,payload,r]) ∧
    D B Γ (programGraph (physicalStatRankMask S K) (suc z) ![q,payload,r])

def OpenPhysicalStatRank : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx ty q payload r f ann k bs es g args : OTerm α) (goal : Formula α),
    D B Γ (ID1Completion.InternalTagArithmeticSyntaxProof.eqn q (labelOutput f ann k bs es)) →
    D B Γ (ID1Completion.InternalTagArithmeticSyntaxProof.eqn r (markInput g args)) →
    D B Γ (unary (literalMember (NumberedWindowArithmeticScalarTargets.fixed S K).window.2) (suc z) f) →
    D B Γ (programGraph (physicalStatRankMask S K) (suc z) ![q,payload,r]) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (sourceRank targetRank : OTerm β),
      (∀ h ∈ Γ, h.relabel j ∈ Δ) →
      D B Δ (unary (headRank S K) sourceRank (addressTerm (ctx.relabel j) (ty.relabel j) (q.relabel j))) →
      D B Δ (unary (headRank S K) targetRank (addressTerm (ctx.relabel j) (ty.relabel j) (r.relabel j))) →
      D B Δ (Accepted equalityTest targetRank sourceRank) →
      D B Δ (goal.relabel j)) → D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatRankTargetsV1
