module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawRunDefinitions
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawRunRootTapeProof

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsMarkRootForwardTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchNumericProof (root)
open NumberedWindowInternalSparseRawRunRootTapeProof (rootTape)
open NumberedWindowInternalSparseRawRun (ownRun)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headFrontLeaf)

def OriginalMarkLowerRunForward : Prop :=
  ∀ (leaves : Nat → Program 3) (other : Program 3) (B : Positive (Fin 1))
    (α : Type) (Γ : List (Formula α)) (f ty k bs es : OTerm α),
    let rₘ := labelOutput f ty k bs z
    let rₗ := labelOutput f ty k bs es
    let qₘ := markInput f bs
    let qₗ := labelOutput f ty (suc k) bs es
    (Nonempty (Derivation B Γ (programGraph (leaves 0) (suc z) ![qₘ,markPayload k,rₘ])) →
      Nonempty (Derivation B Γ (programGraph (ownRun (root (headFrontLeaf leaves)) other)
        (suc z) (rootTape qₘ (markPayload k) rₘ)))) ∧
    (Nonempty (Derivation B Γ (programGraph (leaves 1) (suc z) ![qₗ,lowerPayload,rₗ])) →
      Nonempty (Derivation B Γ (programGraph (ownRun (root (headFrontLeaf leaves)) other)
        (suc z) (rootTape qₗ lowerPayload rₗ))))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsMarkRootForwardTargetsV2
