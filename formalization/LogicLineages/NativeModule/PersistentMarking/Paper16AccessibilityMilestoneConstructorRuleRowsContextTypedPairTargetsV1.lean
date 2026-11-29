module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedChildTargetsV1

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedPairTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusMembersTargetsV1 (focusChecked)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextMemberFramesTargetsV1 (pairedWith)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFocusTargetsV1 (typedFocus)

def OpenTypedPairedMembership : Prop :=
  ∀ (Ann : Program 1) (slot : Nat) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (q w r index qs rs left right a b τa τb : OTerm α),
    D B Γ (programGraph (frameSlot 0 1) index ![q,w,r]) →
    D B Γ (programGraph (frameSlot slot 0) qs ![q,w,r]) →
    D B Γ (programGraph (frameSlot slot 2) rs ![q,w,r]) →
    D B Γ (parserGraph (suc left) qs) → D B Γ (parserGraph (suc right) rs) →
    D B Γ (unary Ann τa a) → D B Γ (unary Ann τb b) →
    D B Γ (programGraph (pairedWith (typedFocus Ann) slot) (rawCons a b) ![q,w,r]) →
    D B Γ (programGraph (pairedWith focusChecked slot) (rawCons a b) ![q,w,r]) ∧
      D B Γ (eqn τa τb) ∧ D B Γ (memberGraph left a ⊓ memberGraph right b)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedPairTargetsV1
