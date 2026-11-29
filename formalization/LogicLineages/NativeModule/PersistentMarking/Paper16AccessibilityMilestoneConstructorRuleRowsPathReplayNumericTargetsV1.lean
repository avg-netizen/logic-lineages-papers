module

public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseAddressPositiveDefinitions
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathAdvanceEvaluationProof

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsPathReplayNumericTargetsV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program evaluate)
open List.Vector
open NumberedWindowFieldAlgorithm (pack)
open NumberedWindowInternalSparseAddressPositive (addressPositive)
open NumberedWindowInternalSparsePathAdvanceEvaluationProof (actualStep)

/-- Agreement is needed only at the actual ordered hop list of this
certificate. The programs may differ on arbitrary other raw inputs. -/
def NumericPathReplay : Prop :=
  ∀ (old new : Program 5) (cv tv : Program 1) (L : Program 3) (x y : Nat) (hops : List Nat),
    (∀ ctx ty hop, hop ∈ hops → actualStep old ctx ty hop = actualStep new ctx ty hop) →
    evaluate (addressPositive cv tv old L) (x ::ᵥ pack hops ::ᵥ y ::ᵥ nil) =
      evaluate (addressPositive cv tv new L) (x ::ᵥ pack hops ::ᵥ y ::ᵥ nil)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsPathReplayNumericTargetsV1
