module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsScopedLabelTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCopyCalibrationTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsScopedRuleTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch conjunction)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram List.Vector
open NumberedWindowCopyAlgorithm (Entries)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalSparsePathAdvanceTargets (ActualRawCalibration packedRaw)
open NumberedWindowScalarAlgorithm (Settings)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (Accepted)
open Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelTargetsV2
  (rawRootAt atCanonicalEndpoints)
open Paper16AccessibilityMilestoneConstructorRuleRowsScopedLabelTargetsV1 (scopedLabelTest)

def ruleGate (L : Program 3) (test : Program 2) (tag arity : Nat) : Program 5 :=
  branch (rawRootAt tag arity) (literal 5 1) (atCanonicalEndpoints L test)

def scopedRuleRaw (cv tv : Program 1) (L : Program 3) (test : Program 2)
    (tag arity : Nat) (raw : Program 5) : Program 5 :=
  branch (scopedLabelTest cv tv) raw (conjunction raw (ruleGate L test tag arity))

def ScopedRuleRawOpen : Prop :=
  ∀ (cv tv : Program 1) (L : Program 3) (test : Program 2) (tag arity : Nat) (raw : Program 5)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx ty q w r src dst : OTerm α),
    let xs := ![ctx,ty,q,w,r]
    Nonempty (Derivation B Γ (programGraph (scopedRuleRaw cv tv L test tag arity raw) (suc z) xs)) →
    Nonempty (Derivation B Γ (programGraph raw (suc z) xs)) ∧
      (Nonempty (Derivation B Γ (programGraph cv (suc z) ![ctx])) →
        Nonempty (Derivation B Γ (programGraph tv (suc z) ![ty])) →
        Nonempty (Derivation B Γ (programGraph L (suc src) ![ctx,ty,q])) →
        Nonempty (Derivation B Γ (programGraph L (suc dst) ![ctx,ty,r])) →
        Nonempty (Derivation B Γ (programGraph (rawRootAt tag arity) (suc z) xs)) →
        Nonempty (Derivation B Γ (Accepted test
          (addressTerm ctx ty dst) (addressTerm ctx ty src))))

def ScopedRuleRawAway : Prop :=
  ∀ (cv tv : Program 1) (L : Program 3) (test : Program 2) (tag arity : Nat) (raw : Program 5)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (xs : Fin 5 → OTerm α),
    Nonempty (Derivation B Γ (programGraph raw (suc z) xs)) →
    Nonempty (Derivation B Γ (programGraph (rawRootAt tag arity) z xs)) →
    Nonempty (Derivation B Γ (programGraph (scopedRuleRaw cv tv L test tag arity raw) (suc z) xs))

def NumericRuleCheck (entries : Entries) (s : Settings) (cv tv : Program 1)
    (L : Program 3) (test : Program 2) (tag arity : Nat) : Prop :=
  ∀ ctx ty q w r,
    let tape := ctx ::ᵥ ty ::ᵥ q ::ᵥ w ::ᵥ r ::ᵥ nil
    packedRaw entries s ctx ty q w r = true →
    evaluate (scopedLabelTest cv tv) tape ≠ 0 →
    evaluate (rawRootAt tag arity) tape ≠ 0 →
    evaluate (atCanonicalEndpoints L test) tape = 1

def ScopedRuleRawCalibration : Prop :=
  ∀ (entries : Entries) (s : Settings) (cv tv : Program 1)
    (L : Program 3) (test : Program 2) (tag arity : Nat) (raw : Program 5),
    ActualRawCalibration entries s raw →
    NumericRuleCheck entries s cv tv L test tag arity →
    ActualRawCalibration entries s (scopedRuleRaw cv tv L test tag arity raw)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsScopedRuleTargetsV1
