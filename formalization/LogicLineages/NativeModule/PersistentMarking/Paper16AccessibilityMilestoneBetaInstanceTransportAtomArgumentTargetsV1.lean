module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportAtomicTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralFullAuxiliaryDecoratorProof

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportAtomArgumentTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators
open ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalNeutralFactsTargets (atom)
open NumberedWindowInternalAtomicRefinement (freeSource bottomSource)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc)
open NumberedWindowInternalSparseAddressPositiveOpenTargets (addressReport)
open NumberedWindowInternalLiteralFullAuxiliaryDecoratorProof (childGuardedLeast)

/-- For atomic arguments the actual aligned argument representative is
already canonical. This uses the original guarded child least program. -/
def AtomicBetaArgumentClass : Prop :=
  ∀ (L₀ : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (u ctx dom arg a : OTerm α),
    D B Γ (addressReport u ctx dom arg) →
    (D B Γ (atom freeSource u) ∨ D B Γ (atom bottomSource u)) →
    D B Γ (programGraph (childGuardedLeast L₀) (suc arg) ![ctx,dom,a]) →
    D B Γ (eqn a arg)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportAtomArgumentTargetsV1
