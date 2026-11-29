module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCopyGuardTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalScratchAppendOpenTargets

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsExtraTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalApplicationValidityStackAppend (append)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalListCodec (consCode)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn z suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparseScratchMembership (scratchMember)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open Paper16AccessibilityMilestoneConstructorRuleRowsCopyGuardTargetsV1 (allCopyRelations)

/-- The FAbs instance extras come from the original extras and the actual
argument of the observed application, on one physical scratch tape. -/
def appendFresh : Program 3 :=
  .composition append ![.projection 1,.composition consCode ![.projection 2,constantZero 3] ]

def memberOfUnion : Program 2 :=
  .composition scratchMember ![.projection 1,.projection 0]

def fAbsExtraCover : Program 3 :=
  .composition (allCopyRelations memberOfUnion) ![.projection 0,appendFresh]

def FAbsExtraOrigin : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (target old fresh child : OTerm α),
    Nonempty (Derivation B Γ (programGraph fAbsExtraCover (suc z) ![target,old,fresh])) →
    Nonempty (Derivation B Γ (memberGraph target child)) →
    Nonempty (Derivation B Γ (memberGraph old child ⊔ eqn fresh child))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsExtraTargetsV1
