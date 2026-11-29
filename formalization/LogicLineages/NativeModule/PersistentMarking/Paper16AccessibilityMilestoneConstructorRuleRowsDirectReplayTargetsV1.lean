module

public import LogicLineages.PersistentMarking.NumberedWindowInternalDirectCoreTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalDirectInsertedScanTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralRootDispatchOpenProof

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsDirectReplayTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalDirectCoreTargets (dCore)
open NumberedWindowInternalDirectInsertedScanTargets (loopAccept)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)

/-- Lifting uses the same three physical class path inputs and the
original derivation context, including arbitrary symbolic endpoints. -/
def OpenPositiveImplication (old new : Program 3) : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (dom cert target : OTerm α),
    D B Γ (programGraph old (suc z) ![dom,cert,target]) →
    D B Γ (programGraph new (suc z) ![dom,cert,target])

def replayRow {α : Type} (old new : Program 3) (decoded removed : OTerm α) : Formula α :=
  (loopAccept old decoded removed).imp (loopAccept new decoded removed)

def replayMotive {α : Type} (old new : Program 3) (removed : OTerm α) : Formula (α ⊕ Fin 1) :=
  replayRow old new (.var (.inr 0)) (removed.relabel Sum.inl)

/-- Replay the exact dCore certificate with every retained and removed
field shared, replacing only genuine positive insertion reports. -/
def OpenDirectReplay : Prop :=
  ∀ (old new : Program 3) (i : Program 1) (count : Program 2),
    OpenPositiveImplication old new →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (s w t : OTerm α),
      D B Γ (programGraph (dCore i old count) (suc z) ![s,w,t]) →
      D B Γ (programGraph (dCore i new count) (suc z) ![s,w,t])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsDirectReplayTargetsV1
