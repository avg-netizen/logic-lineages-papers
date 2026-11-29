module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackZeroShiftTargetsV2
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralNormalizedAuxSyntaxProof
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalStrongInduction
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalStrongInductionSyntaxProof

/-! Introduce the installed unary syntax program from the transparent original structural syntax. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackUnitSyntaxTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalStrongInduction (below lift)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseRawFunctionFrame (termShape)
open NumberedWindowInternalLiteralNormalizedAuxSyntaxProof (unitAuxSyntax)
open Paper16AccessibilityMilestoneStructuralStackAdmissionOpenTargetsV1 (valid)
open Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3 (structuralSyntax)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftTargetsV1 (zeroShiftSyntax)

def NonAuxUnitSyntaxIntro : Prop :=
  ∀ (V TV : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (prior : OTerm α),
    Nonempty (Derivation B Γ (unary termShape z (suc prior))) →
    Nonempty (Derivation B Γ (valid V (suc prior))) →
    Nonempty (Derivation B Γ (valid (unitAuxSyntax V TV) (suc prior)))

def unitSyntaxRow {α : Type} (S Va : Program 1) (raw : OTerm α) : Formula α :=
  (valid S raw).imp (valid Va raw)

def unitSyntaxPredicate {α : Type} (S Va : Program 1) : Formula (α ⊕ Fin 1) :=
  unitSyntaxRow S Va (.var (.inr 0))

def unitSyntaxEarlier {α : Type} (S Va : Program 1) (raw : OTerm α) : Formula α :=
  below (unitSyntaxPredicate S Va) raw

def UnitSyntaxStep : Prop :=
  ∀ (Ann TV HV : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (raw : OTerm α),
    let S := structuralSyntax Ann TV HV
    let Va := unitAuxSyntax (zeroShiftSyntax S TV) TV
    Nonempty (Derivation B Γ (unitSyntaxEarlier S Va raw)) →
    Nonempty (Derivation B Γ (valid S raw)) →
    Nonempty (Derivation B Γ (valid Va raw))

def UnitSyntaxFromStructural : Prop :=
  ∀ (Ann TV HV : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (raw : OTerm α),
    let S := structuralSyntax Ann TV HV
    let V := zeroShiftSyntax S TV
    Nonempty (Derivation B Γ (valid S raw)) →
    Nonempty (Derivation B Γ (valid (unitAuxSyntax V TV) raw))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackUnitSyntaxTargetsV1
