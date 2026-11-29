module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsGuardedRawTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsGuardedForwardTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (ConstructorPrograms)
open Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelTargetsV2
  (rawRootAt atCanonicalEndpoints canonicalMark canonicalLower)
open Paper16AccessibilityMilestoneConstructorRuleRowsCopyReductTargetsV1 (canonicalCopy)
open Paper16AccessibilityMilestoneConstructorRuleRowsInstalledCopyTargetsV1 (guardedHeadRules)

/-- Actual checked nontrigger or an actual triggered root and its positive check. -/
def RawGuardBranch {α : Type} (B : Positive (Fin 1)) (Γ : List (Formula α))
    (trigger test : Program 5) (xs : Fin 5 → OTerm α) : Prop :=
  Nonempty (Derivation B Γ (programGraph trigger z xs)) ∨
    (Nonempty (Derivation B Γ (programGraph trigger (suc z) xs)) ∧
      Nonempty (Derivation B Γ (programGraph test (suc z) xs)))

def GuardedHeadRulesForward : Prop :=
  ∀ (cv tv i : Program 1) (L slot : Program 3) (types : List Nat)
    (Q : ConstructorPrograms) (raw : Program 5)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (xs : Fin 5 → OTerm α),
    Nonempty (Derivation B Γ (programGraph raw (suc z) xs)) →
    RawGuardBranch B Γ (rawRootAt 0 1) (atCanonicalEndpoints L (canonicalMark i slot types Q)) xs →
    RawGuardBranch B Γ (rawRootAt 1 0) (atCanonicalEndpoints L (canonicalLower i slot types Q)) xs →
    RawGuardBranch B Γ (rawRootAt 3 0) (atCanonicalEndpoints L (canonicalCopy i slot types Q)) xs →
    Nonempty (Derivation B Γ (programGraph (guardedHeadRules cv tv i L slot types Q raw) (suc z) xs))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsGuardedForwardTargetsV1
