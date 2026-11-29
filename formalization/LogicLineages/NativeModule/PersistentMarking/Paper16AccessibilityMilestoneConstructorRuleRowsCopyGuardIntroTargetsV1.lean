module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCopyGuardTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCopyGuardIntroTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open Paper16AccessibilityMilestoneConstructorRuleRowsCopyGuardTargetsV1 (allCopyRelations)

def MemberChecks (p : Program 2) (B : Positive (Fin 1)) {α : Type}
    (Γ : List (Formula α)) (bag source : OTerm α) : Prop :=
  ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (child : OTerm β),
    (∀ f ∈ Γ, f.relabel j ∈ Δ) →
    Nonempty (Derivation B Δ (memberGraph (bag.relabel j) child)) →
    Nonempty (Derivation B Δ (programGraph p (suc z) ![child,source.relabel j]))

def OpenCopyGuardIntro : Prop :=
  ∀ (p : Program 2) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (bag source : OTerm α),
    MemberChecks p B Γ bag source →
    Nonempty (Derivation B Γ (programGraph (allCopyRelations p) (suc z) ![bag,source]))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCopyGuardIntroTargetsV1
