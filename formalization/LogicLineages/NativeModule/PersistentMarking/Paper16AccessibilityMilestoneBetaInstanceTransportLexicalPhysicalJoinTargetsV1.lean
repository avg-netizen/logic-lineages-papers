module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalJoinPositiveTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalPhysicalJoinTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRawRequirementsTargetsV1 (joinRequirements)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalJoinReportTargetsV1 (lexicalJoinReport)

def OpenLexicalPhysicalJoin : Prop :=
  ∀ (n : Nat) (L R : Program n) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (tape : Fin n → OTerm α) (need : OTerm α) (goal : Formula α),
    D B Γ (programGraph (.composition joinRequirements ![L,R]) (suc need) tape) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (a b : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (programGraph L (suc a) (fun i => (tape i).relabel j)) →
      D B Δ (programGraph R (suc b) (fun i => (tape i).relabel j)) →
      D B Δ (lexicalJoinReport a b (need.relabel j)) →
      D B Δ (goal.relabel j)) →
    D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalPhysicalJoinTargetsV1
