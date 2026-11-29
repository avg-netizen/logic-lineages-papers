module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmissionShapeTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseParsedFoldSyntaxProof

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextArgsParserTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptance (branch constantZero)
open ID1Completion.InternalLessThan (constantOne)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalSparseParsedFoldSyntaxProof (positiveGraph)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z unary)
open Paper16AccessibilityMilestoneStructuralStackAdmissionOpenTargetsV1 (valid)
open Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3 (argsGuard)

def parserPresent {α : Type} (raw : OTerm α) : Formula α :=
  unary (branch parser (constantZero 1) (constantOne 1)) (suc z) raw

/-- Acceptance by the original arguments guard supplies a positive report
of the original parser, even on open arithmetic source tapes. -/
def OpenGuardedArgsParser : Prop :=
  ∀ (Ann Ty Head Arrow : Program 1) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (raw : OTerm α),
    Nonempty (Derivation B Γ (valid (argsGuard Ann Ty Head Arrow) raw)) →
    Nonempty (Derivation B Γ (parserPresent raw))

/-- Eliminate a positive parser report at its actual scratch eigenvariable. -/
def OpenGuardedArgsParserCases : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (raw : OTerm α)
    (goal : Formula α),
    Nonempty (Derivation B Γ (parserPresent raw)) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (scratch : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      Nonempty (Derivation B Δ (positiveGraph (raw.relabel j) scratch)) →
      Nonempty (Derivation B Δ (goal.relabel j))) →
    Nonempty (Derivation B Γ goal)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextArgsParserTargetsV1
