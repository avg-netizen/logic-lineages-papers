module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonRunsTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRawBoundExistsTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundInstance)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyTargetsV1
  (lexicalInstanceSyntax lexicalInstanceShift)

def OpenLexicalRawBoundExists : Prop :=
  ∀ (F Decl TV HV : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (arg depth ty index : OTerm α) (goal : Formula α),
    let Va := lexicalInstanceSyntax F Decl TV HV
    let H := lexicalInstanceShift F Decl TV HV
    D B Γ (unary Va (suc z) arg) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (image : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (programGraph (boundInstance H) (suc image)
        ![arg.relabel j,depth.relabel j,namedTerm 1 (ty.relabel j) (index.relabel j)]) →
      D B Δ (goal.relabel j)) →
    D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRawBoundExistsTargetsV1
