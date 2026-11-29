module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesRawSlotBoundTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedValidityTargets

/-! Identify the actual base and extra list readouts of a constructor
address from its physical raw coordinate. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeInstHeadSlotsTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalFreshProbeParsedEmitter (rawLeast)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (baseSlots extraSlots)

abbrev D (B : Positive (Fin 1)) {α : Type} (Γ : List (Formula α)) (φ : Formula α) :=
  Nonempty (Derivation B Γ φ)

def OpenConstructorSlotValues : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (x raw : OTerm α),
    D B Γ (unary rawLeast raw x) →
    (∀ (f b : OTerm α), D B Γ (eqn raw (rawCons (numeral 4) (packedBody [f,b]))) →
      D B Γ (unary (header 4 2) (suc z) raw) ∧
      D B Γ (unary baseSlots b x) ∧ D B Γ (unary extraSlots z x)) ∧
    (∀ (f t k b e : OTerm α), D B Γ (eqn raw (rawCons (numeral 5) (packedBody [f,t,k,b,e]))) →
      D B Γ (unary (header 5 5) (suc z) raw) ∧
      D B Γ (unary baseSlots b x) ∧ D B Γ (unary extraSlots e x))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeInstHeadSlotsTargetsV1
