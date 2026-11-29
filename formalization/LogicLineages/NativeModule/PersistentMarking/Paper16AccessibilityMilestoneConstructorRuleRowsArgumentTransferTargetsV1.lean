module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesArgumentTargetsV1

/-! The target constructor's arguments are old computable arguments
when the executed canonical guards report equal or empty scratch bags. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsArgumentTransferTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (constructorArgument scratchBag)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (Accepted compareValues atEndpoint)
open Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelTargetsV2 (emptyScratchTest)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (StackPrograms argumentOf argumentsComputable)

def ExactScratchArgumentTransfer : Prop :=
  ∀ (i : Program 1) (L : Program 3) (types : List Nat) (B : Positive (Fin 1))
    (α : Type) (Γ : List (Formula α)) (y x a : OTerm α),
    Nonempty (Derivation B Γ (Accepted (compareValues equalityTest (scratchBag i L types false)) y x)) →
    (Nonempty (Derivation B Γ (Accepted (compareValues equalityTest (scratchBag i L types true)) y x)) ∨
      Nonempty (Derivation B Γ (Accepted (atEndpoint (emptyScratchTest (scratchBag i L types true)) 0) y x))) →
    Nonempty (Derivation B Γ (programGraph (constructorArgument i L types) (suc z) ![y,a])) →
    Nonempty (Derivation B Γ (programGraph (constructorArgument i L types) (suc z) ![x,a]))

def ExactArgumentComputabilityTransfer : Prop :=
  ∀ (p : Program 3) (h : Program 2) (P : StackPrograms)
    (types : List LogicLineages.OrdinalComparison.Source.Ty)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (y x : OTerm α),
    Nonempty (Derivation B Γ (argumentsComputable p h P types x)) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (a : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      Nonempty (Derivation B Δ (argumentOf P (y.relabel j) a)) →
      Nonempty (Derivation B Δ (argumentOf P (x.relabel j) a))) →
    Nonempty (Derivation B Γ (argumentsComputable p h P types y))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsArgumentTransferTargetsV1
