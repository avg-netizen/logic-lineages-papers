module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesScratchOriginTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesRawSlotBoundTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalDirectTypedListTargets (parsedPayload)
open NumberedWindowInternalFreshProbeParsedEmitter (rawLeast)
open NumberedWindowInternalSparsePathEnvelope (applyUnary)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (baseSlots extraSlots)

def slotReport {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
    (extras : Bool) (x decoded : OTerm α) : Prop :=
  Nonempty (Derivation B Γ
    (unary (applyUnary parsedPayload (if extras then extraSlots else baseSlots)) decoded x))

/-- The accepted decoded member really is below the raw representative
at the original constructor address. Ordinary extra membership is impossible. -/
def RawConstructorSlotBound : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (extras : Bool) (x raw decoded seed : OTerm α),
    Nonempty (Derivation B Γ (unary rawLeast raw x)) →
    slotReport (B := B) (Γ := Γ) extras x decoded →
    Nonempty (Derivation B Γ (memberGraph decoded seed)) →
    ((∀ (f b : OTerm α),
      Nonempty (Derivation B Γ (eqn raw (rawCons (numeral 4) (packedBody [f,b])))) →
      Nonempty (Derivation B Γ (ltF seed raw))) ∧
    (∀ (f t k b e : OTerm α),
      Nonempty (Derivation B Γ (eqn raw (rawCons (numeral 5) (packedBody [f,t,k,b,e])))) →
      Nonempty (Derivation B Γ (ltF seed raw))))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesRawSlotBoundTargetsV1
