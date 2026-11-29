module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackRawRankBuildTargetsV1

/-! Recover the actual predecessor and selected stage report. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackRawRankReadTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalAuxExchangeMemoStepTargets (binaryAfter)
open NumberedWindowInternalSparseFieldParser (scratchTable)
open NumberedWindowInternalSparsePair (fieldCons)
open NumberedWindowInternalSparsePathEnvelope (applyUnary)
open Paper16AccessibilityMilestoneStructuralStackRawRankProjectionTargetsV1 (selectedRawRow)
open Paper16AccessibilityMilestoneStructuralStackRawRankBuildTargetsV1 (stageColumn rowColumn)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)

def OpenRawRankRead : Prop :=
  ∀ (Base : Program 2) (head tail : Program 4) (term : Bool) (B : Positive (Fin 1))
    (α : Type) (Γ : List (Formula α)) (prior value : OTerm α) (goal : Formula α),
    let R := binaryAfter fieldCons head tail
    G B Γ (applyUnary (rowColumn term) (selectedRawRow Base R)) value ![suc prior] →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (old : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      G B Δ (scratchTable Base R) old ![prior.relabel j,z,z] →
      G B Δ (stageColumn term head tail) (value.relabel j) ![prior.relabel j,old,z,z] →
      Nonempty (Derivation B Δ (goal.relabel j))) →
    Nonempty (Derivation B Γ goal)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackRawRankReadTargetsV1
