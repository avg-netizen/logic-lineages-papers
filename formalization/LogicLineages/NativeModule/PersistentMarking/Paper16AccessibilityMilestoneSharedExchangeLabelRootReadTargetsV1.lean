module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentLabelImageTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedMarkReadTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedLowerReadoutTargetsV1

/-! The accepted original Mark and Lower leaves retain the literal witness
and determine the physical result of the installed directed checker. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeLabelRootReadTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralAuxRootLeaf (leafAtAuxiliary)
open NumberedWindowInternalLiteralBetaLeafProof (withBetaLeaf)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawInstallationTargetsV1 (typedStrictDualRaw)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsClosedFrontTargetsV1 (fAbsClosedFrontLeaf)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1
  (forwardLabelLeaf markInput labelOutput markPayload lowerPayload)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkTargetsV1 (labelFrontLeaf)
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headFrontLeaf)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)

def OpenForwardLabelRawBranches : Prop :=
  ∀ (C : Program 3) (s : Settings) (Ann V rawT T : Program 1)
    (U rawBase base : Program 2) (leaves : Nat → Program 3)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx ty q w r stamp : OTerm α),
    let leaf := withBetaLeaf V U (headFrontLeaf (fAbsClosedFrontLeaf V (labelFrontLeaf (leafAtAuxiliary leaves))))
    let raw := typedStrictDualRaw C s leaf Ann rawBase base rawT V T
    G B Γ raw (suc z) ![ctx,ty,q,w,r] →
    (D B Γ (eqn w (rootWitnessTerm (markPayload stamp))) →
      D B Γ (bit (labelFrontLeaf leaves 0) ![q,markPayload stamp,r])) ∧
    (D B Γ (eqn w (rootWitnessTerm lowerPayload)) →
      D B Γ (bit (labelFrontLeaf leaves 1) ![q,lowerPayload,r]))

def OpenForwardMarkFields : Prop :=
  ∀ (V Decl : Program 1) (origin leaves : Nat → Program 3),
    leaves 0 = forwardLabelLeaf V Decl origin 0 →
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (q r stamp : OTerm α) (goal : Formula α),
    D B Γ (bit (labelFrontLeaf leaves 0) ![q,markPayload stamp,r]) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (head stored bs : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      D B Δ (eqn (q.relabel j) (markInput head bs)) →
      D B Δ (eqn (r.relabel j) (labelOutput head stored (stamp.relabel j) bs z)) →
      D B Δ (unary Decl stored head) →
      D B Δ (goal.relabel j)) →
    D B Γ goal

def OpenForwardLowerFields : Prop :=
  ∀ (V Decl : Program 1) (origin leaves : Nat → Program 3),
    leaves 1 = forwardLabelLeaf V Decl origin 1 →
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (q r : OTerm α) (goal : Formula α),
    D B Γ (bit (labelFrontLeaf leaves 1) ![q,lowerPayload,r]) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (head stored stamp bs es : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      D B Δ (eqn (q.relabel j) (labelOutput head stored (suc stamp) bs es)) →
      D B Δ (eqn (r.relabel j) (labelOutput head stored stamp bs es)) →
      D B Δ (goal.relabel j)) →
    D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeLabelRootReadTargetsV1
