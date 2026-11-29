module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesArgumentDepthTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralFiniteScalarGuardProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseCanonicalAddressThinDefinitions

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesArgumentFiniteDepthTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeParsedEmitter (rawLeast)
open NumberedWindowInternalLiteralFiniteScalarGuardProof (finiteScalar)
open NumberedWindowInternalLiteralTypedMemoLeastLawsProof (memoFilteredLeast)
open NumberedWindowInternalSparseCanonicalAddressThinDefinitions (addressScalar)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowScalarAlgorithm (Settings)
open Paper16AccessibilityMilestoneConstructorCoordinatesArgumentDepthTargetsV1 (ConstructorPackedShape)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (constructorArgument)
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (guardedChildLeast)
open Paper16AccessibilityMilestoneRawDepthTargetsV3 (rawDepthAt)

/-- Unrestricted child address in the exact finite selected installation.
Address positivity is inferred internally from actual typed scratch acceptance. -/
def ConstructorArgumentFiniteDepth : Prop :=
  ∀ (C : Program 3) (Base : Program 4) (s : Settings) (Q : Program 3)
    (cv tv : Program 1) (scalarTypes slotTypes : List Nat)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (n x a raw : OTerm α),
    let L := memoFilteredLeast C Base s
    let i := finiteScalar (addressScalar cv tv Q L) scalarTypes
    Nonempty (Derivation B Γ (rawDepthAt (suc n) x)) →
    Nonempty (Derivation B Γ (unary rawLeast raw x)) →
    ConstructorPackedShape (B := B) Γ raw →
    Nonempty (Derivation B Γ (programGraph (constructorArgument i (guardedChildLeast Q L) slotTypes)
      (suc z) ![x,a])) →
    Nonempty (Derivation B Γ (rawDepthAt n a))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesArgumentFiniteDepthTargetsV1
