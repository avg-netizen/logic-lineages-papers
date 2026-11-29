module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesRawSlotBoundTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesArgumentTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesArgumentDepthTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalFreshProbeParsedEmitter (rawLeast)
open NumberedWindowInternalLiteralTypedMemoLeastLawsProof (memoFilteredLeast)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowScalarAlgorithm (Settings)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (constructorArgument)
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (guardedChildLeast)
open Paper16AccessibilityMilestoneRawDepthTargetsV3 (rawDepthAt)

def ConstructorPackedShape {B : Positive (Fin 1)} {α : Type} (Γ : List (Formula α)) (raw : OTerm α) : Prop :=
  (∃ f b : OTerm α,
    Nonempty (Derivation B Γ (eqn raw (rawCons (numeral 4) (packedBody [f,b]))))) ∨
  (∃ f t k b e : OTerm α,
    Nonempty (Derivation B Γ (eqn raw (rawCons (numeral 5) (packedBody [f,t,k,b,e])))))

/-- The same argument address accepted by the actual selected constructor
bag programs satisfies the raw-depth predecessor predicate. -/
def ConstructorArgumentDepth : Prop :=
  ∀ (C : Program 3) (Base : Program 4) (s : Settings) (Q : Program 3)
    (i : Program 1) (types : List Nat)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (n x a raw : OTerm α),
    Nonempty (Derivation B Γ (rawDepthAt (suc n) x)) →
    Nonempty (Derivation B Γ (unary rawLeast raw x)) →
    ConstructorPackedShape (B := B) Γ raw →
    Nonempty (Derivation B Γ (programGraph
      (constructorArgument i (guardedChildLeast Q (memoFilteredLeast C Base s)) types)
      (suc z) ![x,suc a])) →
    Nonempty (Derivation B Γ (rawDepthAt n (suc a)))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesArgumentDepthTargetsV1
