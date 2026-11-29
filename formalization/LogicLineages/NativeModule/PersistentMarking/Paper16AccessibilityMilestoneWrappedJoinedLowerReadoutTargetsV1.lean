module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedRootLeafTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2

/-! The exact positive Lower leaf reads both physical numbered nodes and
reports the retained raw fields and the original strict label comparison. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedLowerReadoutTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalLessThan (ltTest)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalLiteralAtomicRawGuardProof (guardedRaw)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalLiteralStrictDualChildProof (strictDualRaw)
open NumberedWindowInternalSparsePathEnvelope (field)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (Accepted)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkTargetsV1 (LowerReport labelFrontLeaf)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput lowerPayload)
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headFrontLeaf)

structure LowerEndpointReports (B : Positive (Fin 1)) {α : Type} (Γ : List (Formula α))
    (q r f t l bs es g t' l' bs' es' : OTerm α) : Prop where
  qPacked : D B Γ (eqn q (labelOutput f t l bs es))
  rPacked : D B Γ (eqn r (labelOutput g t' l' bs' es'))
  qLabel : D B Γ (unary (header 5 5) (suc z) q ⊓ unary (field 2) l q)
  rLabel : D B Γ (unary (header 5 5) (suc z) r ⊓ unary (field 2) l' r)
  head : D B Γ (eqn f g)
  type : D B Γ (eqn t t')
  base : D B Γ (eqn bs bs')
  extras : D B Γ (eqn es es')
  label : D B Γ (Accepted ltTest l' l)

def OpenLowerFrontLeafReport : Prop :=
  ∀ (leaves : Nat → Program 3) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (q payload r : OTerm α),
    D B Γ (bit (labelFrontLeaf leaves 1) ![q,payload,r]) → LowerReport B Γ ![q,payload,r]

def OpenLowerEndpointReports : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (q payload r : OTerm α) (goal : Formula α),
    LowerReport B Γ ![q,payload,r] →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (f t l bs es g t' l' bs' es' : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      LowerEndpointReports B Δ (q.relabel j) (r.relabel j) f t l bs es g t' l' bs' es' →
      D B Δ (goal.relabel j)) → D B Γ goal

def OpenStrictDualLowerEndpointReports : Prop :=
  ∀ (C : Program 3) (s : Settings) (leaf underlying : Nat → Program 3) (other : Program 3)
    (rawBase base : Program 2) (rawT V T : Program 1)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx ty q w r : OTerm α) (goal : Formula α),
    leaf 1 = headFrontLeaf (labelFrontLeaf underlying) 1 →
    D B Γ (eqn w (rootWitnessTerm (lowerPayload : OTerm α))) →
    D B Γ (programGraph (guardedRaw (strictDualRaw C s leaf other rawBase base rawT V T))
      (suc z) ![ctx,ty,q,w,r]) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (f t l bs es g t' l' bs' es' : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      LowerEndpointReports B Δ (q.relabel j) (r.relabel j) f t l bs es g t' l' bs' es' →
      D B Δ (goal.relabel j)) → D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedLowerReadoutTargetsV1
