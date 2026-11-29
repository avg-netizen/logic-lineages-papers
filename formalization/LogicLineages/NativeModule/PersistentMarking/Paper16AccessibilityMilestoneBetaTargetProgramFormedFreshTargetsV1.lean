module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramFormedWindowTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramFreshAssemblyTargetsV2

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramFormedFreshTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalCoverLambdaLexicalWindowTargets (ActualPrecedingLambdaChild)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc rawCons)
open NumberedWindowInternalSparseAddressPositiveOpenTargets (addressReport)
open NumberedWindowInternalNeutralFactsTargets (atom)
open NumberedWindowInternalAtomicRefinement (freeSource)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open Paper16AccessibilityMilestoneBetaTargetProgramFreshAssemblyTargetsV2 (FreshRawInstance)
open Paper16AccessibilityMilestoneBetaTargetProgramFormedWindowTargetsV1 (formedResultBase)

/-- Actual substitution with a free argument after the lexical child
has been recovered from the original selected formed lambda parent. -/
def FreshFromFormedChild (s : Settings) (seed : Program 2) (T V TV M : Program 1)
    (U : Program 2) : Prop :=
  let Q := joinedAuxiliaryWindow s (formedResultBase s seed T) T V TV M
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (u ctx bind body result childTy arg : OTerm α) (goal : Formula α),
    ActualPrecedingLambdaChild s seed T B Γ ctx bind body result childTy →
    D B Γ (addressReport u ctx bind arg) → D B Γ (atom freeSource u) →
    D B Γ (windowAt Q ctx bind arg) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (r : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (programGraph U (suc r) ![arg.relabel j,body.relabel j]) →
      D B Δ (windowAt Q (ctx.relabel j) (childTy.relabel j) r) →
      D B Δ (goal.relabel j)) →
    D B Γ goal

def FreshRawInstanceFromFormed : Prop :=
  ∀ (s : Settings) (seed : Program 2) (T V TV M : Program 1) (U : Program 2),
    FreshFromFormedChild s seed T V TV M U →
    FreshRawInstance (joinedAuxiliaryWindow s (formedResultBase s seed T) T V TV M) U

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramFormedFreshTargetsV1
