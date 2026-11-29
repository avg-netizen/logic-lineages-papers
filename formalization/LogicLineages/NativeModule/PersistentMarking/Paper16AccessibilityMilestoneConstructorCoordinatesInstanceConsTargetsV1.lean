module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedConsTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSparseParsedCasesTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesInstanceConsTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1 (singletonMatrixValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEmptyArgsTargetsV1 (matrixArgumentValue)

def MatrixConsImageCases : Prop :=
  ∀ (bound : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (input depth head tail output : OTerm α) (goal : Formula α),
    D B Γ (programGraph (matrixArgumentValue bound) output ![input,depth,rawCons head tail]) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (first rest : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (programGraph (singletonMatrixValue bound) (suc first)
        ![input.relabel j,depth.relabel j,head.relabel j]) →
      D B Δ (programGraph (matrixArgumentValue bound) rest
        ![input.relabel j,depth.relabel j,tail.relabel j]) →
      D B Δ (eqn (output.relabel j) (rawCons first rest)) →
      D B Δ (goal.relabel j)) →
    D B Γ goal

/-- Peel membership of an actual parsed mapped cons. In the head
branch the index occurrence is the declared mapped term. In the
tail branch the parser and membership are both on the actual tail. -/
def ParsedConsMemberCases : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (first rest out scratch key : OTerm α) (goal : Formula α),
    D B Γ (eqn out (rawCons first rest)) →
    D B Γ (parserGraph (suc scratch) out) →
    D B Γ (memberGraph scratch key) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (eqn (first.relabel j) (key.relabel j)) →
      D B Δ (goal.relabel j)) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (tailScratch : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (parserGraph (suc tailScratch) (rest.relabel j)) →
      D B Δ (memberGraph tailScratch (key.relabel j)) →
      D B Δ (goal.relabel j)) →
    D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesInstanceConsTargetsV1
