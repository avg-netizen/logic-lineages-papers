module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramRootTargetsV2
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralBetaLeafOpenProof
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSyntaxProof

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLeafTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators
open ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z unary)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open NumberedWindowInternalLiteralBetaLeafOpenProof (rawLambdaTerm)
open NumberedWindowInternalLiteralBetaLeafProof (withBetaLeaf)
open Paper16AccessibilityMilestoneBetaTargetProgramRootTargetsV2 (betaPayload)
open Paper16AccessibilityMilestoneBetaTargetProgramTargetsV3 (applicationSeed rawInstance)

/-- Introduction of the installed beta leaf on the literal source seed,
with the verified graph of the actual singleton program. -/
def CanonicalBetaLeaf : Prop :=
  ∀ (V : Program 1) (U : Program 2) (leaves : Nat → Program 3)
      (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
      (dom cod fn arg body r : OTerm α),
    let q := auxiliaryTerm dom cod fn arg
    D B Γ (unary V (suc z) q) →
    D B Γ (unary V (suc z) r) →
    D B Γ (eqn fn (rawLambdaTerm dom body)) →
    D B Γ (programGraph U (suc r) ![arg,body]) →
    D B Γ (bit (withBetaLeaf V U leaves 6) ![q,betaPayload,r])

/-- The calculated beta-instance coordinate is the predecessor of the
same successful singleton graph at the canonical argument and body. -/
def CanonicalRawInstance : Prop :=
  ∀ (U : Program 2) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
      (x u w dom cod fn arg bind body r : OTerm α),
    let q := auxiliaryTerm dom cod fn arg
    D B Γ (programGraph applicationSeed q ![x,u,w]) →
    D B Γ (eqn fn (rawLambdaTerm bind body)) →
    D B Γ (programGraph U (suc r) ![arg,body]) →
    D B Γ (programGraph (rawInstance U) r ![x,u,w])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLeafTargetsV1
