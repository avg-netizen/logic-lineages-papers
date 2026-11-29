module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapCasesTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePathEnvelopeTargets (z)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapTargetsV1 (scratchMap)

def ScratchMapNilRead : Prop :=
  ∀ (F : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (arg depth out : OTerm α),
    D B Γ (programGraph (scratchMap F) out ![z,arg,depth]) → D B Γ (eqn out z)

/-- Invert the actual scratch list recursion. Both component reports
come from the original map with the same passive argument and depth. -/
def ScratchMapConsCases : Prop :=
  ∀ (F : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (input arg depth head tail out : OTerm α) (goal : Formula α),
    D B Γ (consGraph input head tail) →
    D B Γ (programGraph (scratchMap F) out ![input,arg,depth]) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (mappedHead mappedTail : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (programGraph F mappedHead ![arg.relabel j,depth.relabel j,head.relabel j]) →
      D B Δ (programGraph (scratchMap F) mappedTail ![tail.relabel j,arg.relabel j,depth.relabel j]) →
      D B Δ (consGraph (out.relabel j) mappedHead mappedTail) →
      D B Δ (goal.relabel j)) →
    D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapCasesTargetsV1
