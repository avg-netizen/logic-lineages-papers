module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonSlotsTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundMachineProof

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonRunsTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundInstance)

def OpenLexicalSingletonRuns : Prop :=
  ∀ (H : Program 2) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (arg depth ty index : OTerm α),
    let raw := namedTerm 1 ty index
    (D B Γ (ltF index depth) → D B Γ (programGraph (boundInstance H) (suc raw) ![arg,depth,raw])) ∧
    (∀ older : OTerm α,
      D B Γ (ltF depth index) → D B Γ (eqn index (suc older)) →
      D B Γ (programGraph (boundInstance H) (suc (namedTerm 1 ty older)) ![arg,depth,raw])) ∧
    (∀ image : OTerm α,
      D B Γ (eqn index depth) →
      D B Γ (programGraph H (suc image) ![arg,depth]) →
      D B Γ ((eqn depth z).imp (eqn arg image)) →
      D B Γ (programGraph (boundInstance H) (suc image) ![arg,depth,raw]))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonRunsTargetsV1
