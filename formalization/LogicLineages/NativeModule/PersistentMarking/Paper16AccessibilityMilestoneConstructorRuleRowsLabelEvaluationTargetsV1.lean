module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsScopedLabelTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowAtomicPositiveTargets

/-! Successful numerical evaluation of the actual canonical mark/lower
gates from reports of the original executable coordinates. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsLabelEvaluationTargetsV1

open LogicLineages.ComputabilityKnowledge GorbowPRProgram List.Vector
open NumberedWindowAtomicPositiveTargets (packedAddress)
open NumberedWindowInternalSparsePathEnvelope (run)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (scratchBag)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (ordinaryHeader numberedHeader finiteLabelValue)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (ConstructorPrograms)
open Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelTargetsV2

def CanonicalEndpointEvaluation : Prop :=
  ∀ (L : Program 3) (test : Program 2) (ctx ty q w r a b : Nat),
    evaluate L (ctx ::ᵥ ty ::ᵥ q ::ᵥ nil) = a+1 →
    evaluate L (ctx ::ᵥ ty ::ᵥ r ::ᵥ nil) = b+1 →
    evaluate (atCanonicalEndpoints L test) (ctx ::ᵥ ty ::ᵥ q ::ᵥ w ::ᵥ r ::ᵥ nil) =
      evaluate test (packedAddress ctx ty b ::ᵥ packedAddress ctx ty a ::ᵥ nil)

structure SharedLabelFields (i : Program 1) (slotLeast : Program 3) (types : List Nat)
    (Q : ConstructorPrograms) (y x : Nat) : Prop where
  rank : run Q.rank y = run Q.rank x
  base : run Q.base y = run Q.base x
  baseScratch : run (scratchBag i slotLeast types false) y = run (scratchBag i slotLeast types false) x
  numbered : run numberedHeader y = 1

def LabelGateEvaluation : Prop :=
  ∀ (i : Program 1) (slotLeast : Program 3) (types : List Nat) (Q : ConstructorPrograms) (y x : Nat),
    SharedLabelFields i slotLeast types Q y x →
    (run ordinaryHeader x = 1 →
      run (scratchBag i slotLeast types true) y = 0 →
      evaluate (canonicalMark i slotLeast types Q) (y ::ᵥ x ::ᵥ nil) = 1) ∧
    (run numberedHeader x = 1 →
      run finiteLabelValue y < run finiteLabelValue x →
      run (scratchBag i slotLeast types true) y = run (scratchBag i slotLeast types true) x →
      evaluate (canonicalLower i slotLeast types Q) (y ::ᵥ x ::ᵥ nil) = 1)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsLabelEvaluationTargetsV1
