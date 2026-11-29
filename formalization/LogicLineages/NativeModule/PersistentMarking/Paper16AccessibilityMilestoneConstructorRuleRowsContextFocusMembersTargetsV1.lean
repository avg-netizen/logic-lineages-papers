module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusReplaceTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsLiteralTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipTargets

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusMembersTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch conjunction constantZero)
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program evaluate)
open List.Vector
open NumberedWindowInternalFreshProbeDispatchProgram (afterPredecessor)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldCell (cellHead cellTail)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc rawCons)
open NumberedWindowInternalSparseScratchMembership (scratchMember)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusTargetsV1 (contextFocus)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsLiteralTargetsV1 (nonzeroBit)

def focusParse (i : Fin 3) : Program 3 := .composition parser ![.projection i]

def focusMember (i : Fin 3) (pick : Program 1) : Program 3 :=
  .composition scratchMember ![afterPredecessor (focusParse i),.composition pick ![contextFocus] ]

def focusDecodable : Program 3 := conjunction (nonzeroBit (focusParse 1)) (nonzeroBit (focusParse 2))

def focusBothMembers : Program 3 := conjunction (focusMember 1 cellHead) (focusMember 2 cellTail)

/-- Retain the original result on every input. When both physical
parsers succeed, also check both actual selected list occurrences. -/
def focusChecked : Program 3 := branch focusDecodable contextFocus
  (branch focusBothMembers (constantZero 3) contextFocus)

def FocusMemberCalibration : Prop :=
  ∀ i q r, evaluate focusChecked (i ::ᵥ q ::ᵥ r ::ᵥ nil) = evaluate contextFocus (i ::ᵥ q ::ᵥ r ::ᵥ nil)

def OpenFocusCheckedMembers : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (i q r ls rs a b : OTerm α),
    D B Γ (parserGraph (suc ls) q) → D B Γ (parserGraph (suc rs) r) →
    D B Γ (programGraph focusChecked (rawCons a b) ![i,q,r]) →
    D B Γ (programGraph contextFocus (rawCons a b) ![i,q,r]) ∧
      D B Γ (memberGraph ls a ⊓ memberGraph rs b)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusMembersTargetsV1
