module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsInstalledCopyTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsGuardedRawTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot)
open NumberedWindowInternalSparseRawTick (rootTest)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (ConstructorPrograms)
open Paper16AccessibilityMilestoneConstructorRuleRowsInstalledCopyTargetsV1 (guardedHeadRules)

def GuardedHeadRulesOpen : Prop :=
  ∀ (cv tv i : Program 1) (L slot : Program 3) (types : List Nat)
    (Q : ConstructorPrograms) (old : Program 5)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx ty q w r : OTerm α),
    let xs := ![ctx,ty,q,w,r]
    let raw := guardedHeadRules cv tv i L slot types Q old
    (Nonempty (Derivation B Γ (programGraph raw (suc z) xs)) →
      Nonempty (Derivation B Γ (programGraph old (suc z) xs))) ∧
    (Nonempty (Derivation B Γ (programGraph old (suc z) xs)) →
      Nonempty (Derivation B Γ (programGraph rootTest z ![q,w,r])) →
      Nonempty (Derivation B Γ (programGraph raw (suc z) xs))) ∧
    (∀ (tag : Nat) (payload : OTerm α) (fields : List (OTerm α)),
      tag ≠ 0 → tag ≠ 1 → tag ≠ 3 →
      Nonempty (Derivation B Γ (programGraph old (suc z) xs)) →
      Nonempty (Derivation B Γ (programGraph (frameSlot 0 1) payload ![q,w,r])) →
      Nonempty (Derivation B Γ (eqn payload (rawCons (numeral tag) (packedBody fields)))) →
      Nonempty (Derivation B Γ (programGraph raw (suc z) xs)))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsGuardedRawTargetsV1
