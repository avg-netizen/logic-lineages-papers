module

public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScanWitnessTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralRootDispatchOpenProof
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalOrderSyntaxProof

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramWitnessScanTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseDirectedSeen (scan acceptEdge)
open NumberedWindowInternalSparsePathEnvelopeTargets (z suc)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)

/-- Search the original scratch list, passing its own code as the comparison
key. An occurrence in that list is strictly smaller than the list code,
so the equality branch has no witness. -/
def witnessScan (Q : Program 4) : Program 3 :=
  .composition (scan Q) ![.projection 0,.projection 1,.projection 2,.projection 0]

def ScratchMemberRawBound : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (pool member : OTerm α),
    D B Γ ((memberGraph pool member).imp (ltF member pool))

def WitnessScanIntro : Prop :=
  ∀ (Q : Program 4) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (pool fixedA fixedB q : OTerm α),
    D B Γ (memberGraph pool q) →
    D B Γ (acceptEdge Q fixedA fixedB q pool) →
    D B Γ (programGraph (witnessScan Q) (suc z) ![pool,fixedA,fixedB])

def WitnessScanCases : Prop :=
  ∀ (Q : Program 4) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (pool fixedA fixedB : OTerm α) (goal : Formula α),
    D B Γ (programGraph (witnessScan Q) (suc z) ![pool,fixedA,fixedB]) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (q : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      D B Δ (memberGraph (pool.relabel j) q) →
      D B Δ (acceptEdge Q (fixedA.relabel j) (fixedB.relabel j) q (pool.relabel j)) →
      D B Δ (goal.relabel j)) →
    D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramWitnessScanTargetsV1

