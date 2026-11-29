module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextMemberFramesTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextPairOpenTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextMemberOpenTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc rawCons)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusMembersTargetsV1 (focusChecked)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusTargetsV1 (contextFocus)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextMemberFramesTargetsV1 (pairedWith)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFrameTargetsV1 (pairedChildren)

/-- The original focus remains visible underneath each positive guarded run. -/
def OpenCheckedFocusErase : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (xs : Fin 3 → OTerm α) (n : OTerm α),
    D B Γ (programGraph focusChecked (suc n) xs) → D B Γ (programGraph contextFocus (suc n) xs)

def OpenCheckedPairErase : Prop :=
  ∀ (slot : Nat) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (q w r n : OTerm α),
    D B Γ (programGraph (pairedWith focusChecked slot) (suc n) ![q,w,r]) →
    D B Γ (programGraph (pairedChildren slot) (suc n) ![q,w,r])

/-- The selected slot and witness coordinates are the same actual
original field reads used by the checked frame. -/
def OpenCheckedPairMembers : Prop :=
  ∀ (slot : Nat) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (q w r index qs rs left right a b : OTerm α),
    D B Γ (programGraph (frameSlot 0 1) index ![q,w,r]) →
    D B Γ (programGraph (frameSlot slot 0) qs ![q,w,r]) →
    D B Γ (programGraph (frameSlot slot 2) rs ![q,w,r]) →
    D B Γ (parserGraph (suc left) qs) → D B Γ (parserGraph (suc right) rs) →
    D B Γ (programGraph (pairedWith focusChecked slot) (rawCons a b) ![q,w,r]) →
    D B Γ (memberGraph left a ⊓ memberGraph right b)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextMemberOpenTargetsV1
