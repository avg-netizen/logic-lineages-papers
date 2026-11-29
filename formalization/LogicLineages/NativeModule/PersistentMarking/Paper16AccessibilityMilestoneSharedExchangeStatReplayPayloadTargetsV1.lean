module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatShapeTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserTargets

/-! The mapped dense partition is repacked into an original physical
tag-4 certificate. Every reported list still uses its real parser. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatReplayPayloadTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalScratchAppendOpenTargets (appendGraph)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput markInput)
open Paper16AccessibilityMilestoneWrappedJoinedStatBagsTargetsV1 (PhysicalStatBagReads)
open Paper16AccessibilityMilestoneWrappedJoinedStatShapeTargetsV1 (PhysicalStatShape)
open SourceComputabilityFormulaSupportProof (numeral)

def statReplayPart {α : Type} (kept removed added : OTerm α) : OTerm α :=
  rawCons (numeral 0) (packedBody [kept,removed,added])

def statReplayPayload {α : Type} (kept removed added : OTerm α) : OTerm α :=
  rawCons (numeral 4) (packedBody [statReplayPart kept removed added])

def OpenStatReplayPayload : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (q r f ann k base extras g args src dst ks rs ads left right : OTerm α) (goal : Formula α),
    D B Γ (eqn q (labelOutput f ann (suc k) base extras)) →
    D B Γ (eqn r (markInput g args)) →
    D B Γ (unary parser (suc src) base) →
    D B Γ (unary parser (suc dst) args) →
    D B Γ (appendGraph left ks rs) →
    D B Γ (appendGraph right ks ads) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (kept removed added : OTerm β),
      (∀ h ∈ Γ, h.relabel j ∈ Δ) →
      PhysicalStatShape B Δ (q.relabel j) (statReplayPayload kept removed added) (r.relabel j)
        (f.relabel j) (ann.relabel j) (k.relabel j) (base.relabel j) (extras.relabel j)
        (g.relabel j) (args.relabel j) (statReplayPart kept removed added) kept removed added →
      D B Δ (unary parser (suc (ks.relabel j)) kept) →
      D B Δ (unary parser (suc (rs.relabel j)) removed) →
      D B Δ (unary parser (suc (ads.relabel j)) added) →
      PhysicalStatBagReads B Δ (base.relabel j) (args.relabel j) kept removed added
        (src.relabel j) (dst.relabel j) (ks.relabel j) (rs.relabel j) (ads.relabel j)
        (left.relabel j) (right.relabel j) →
      D B Δ (goal.relabel j)) → D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatReplayPayloadTargetsV1
