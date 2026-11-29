module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelTargetsV2
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathAdvanceTargets

/-! Keep the original raw behavior on tapes outside the installed
context and result type validators. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsScopedLabelTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch conjunction)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge GorbowPRProgram List.Vector
open NumberedWindowCopyAlgorithm (Entries)
open NumberedWindowInternalSparsePathAdvanceTargets (ActualRawCalibration packedRaw)
open NumberedWindowScalarAlgorithm (Settings)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (ConstructorPrograms)
open Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelTargetsV2

def scopedLabelTest (cv tv : Program 1) : Program 5 :=
  conjunction (.composition cv ![.projection 0]) (.composition tv ![.projection 1])

def scopedLabelRaw (cv tv i : Program 1) (L slotLeast : Program 3) (types : List Nat)
    (Q : ConstructorPrograms) (raw : Program 5) : Program 5 :=
  branch (scopedLabelTest cv tv) raw (guardLabelRaw i L slotLeast types Q raw)

def ScopedLabelRawOpen : Prop :=
  ∀ (cv tv i : Program 1) (L slotLeast : Program 3) (types : List Nat) (Q : ConstructorPrograms)
    (raw : Program 5) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx ty q w r : OTerm α),
    let xs := ![ctx,ty,q,w,r]
    let Scope := scopedLabelTest cv tv
    let Label := guardLabelRaw i L slotLeast types Q raw
    let chosen := scopedLabelRaw cv tv i L slotLeast types Q raw
    Nonempty (Derivation B Γ (programGraph chosen (suc z) xs)) →
    Nonempty (Derivation B Γ (programGraph raw (suc z) xs)) ∧
    (Nonempty (Derivation B Γ (programGraph cv (suc z) ![ctx])) →
      Nonempty (Derivation B Γ (programGraph tv (suc z) ![ty])) →
      Nonempty (Derivation B Γ (programGraph Label (suc z) xs)))

def ScopedLabelRawAwayFromRules : Prop :=
  ∀ (cv tv i : Program 1) (L slotLeast : Program 3) (types : List Nat) (Q : ConstructorPrograms)
    (raw : Program 5) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (xs : Fin 5 → OTerm α),
    Nonempty (Derivation B Γ (programGraph raw (suc z) xs)) →
    Nonempty (Derivation B Γ (programGraph (rawRootAt 0 1) z xs)) →
    Nonempty (Derivation B Γ (programGraph (rawRootAt 1 0) z xs)) →
    Nonempty (Derivation B Γ (programGraph (scopedLabelRaw cv tv i L slotLeast types Q raw) (suc z) xs))

def NumericLabelChecks (entries : Entries) (s : Settings) (cv tv i : Program 1)
    (L slotLeast : Program 3) (types : List Nat) (Q : ConstructorPrograms) : Prop :=
  ∀ ctx ty q w r,
    let xs := ctx ::ᵥ ty ::ᵥ q ::ᵥ w ::ᵥ r ::ᵥ nil
    packedRaw entries s ctx ty q w r = true →
    evaluate (scopedLabelTest cv tv) xs ≠ 0 →
    (evaluate (rawRootAt 0 1) xs ≠ 0 →
      evaluate (atCanonicalEndpoints L (canonicalMark i slotLeast types Q)) xs = 1) ∧
    (evaluate (rawRootAt 1 0) xs ≠ 0 →
      evaluate (atCanonicalEndpoints L (canonicalLower i slotLeast types Q)) xs = 1)

def ScopedLabelRawCalibration : Prop :=
  ∀ (entries : Entries) (s : Settings) (cv tv i : Program 1) (L slotLeast : Program 3)
    (types : List Nat) (Q : ConstructorPrograms) (raw : Program 5),
    ActualRawCalibration entries s raw →
    NumericLabelChecks entries s cv tv i L slotLeast types Q →
    ActualRawCalibration entries s (scopedLabelRaw cv tv i L slotLeast types Q raw)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsScopedLabelTargetsV1
