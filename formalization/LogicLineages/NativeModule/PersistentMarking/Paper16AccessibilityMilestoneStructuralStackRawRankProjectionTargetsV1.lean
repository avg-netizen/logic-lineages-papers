module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackRawRankMemoTargetsV1

/-! Project the two physical columns without changing an earlier raw key. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackRawRankProjectionTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparseFieldParser (scratchRow scratchTable)
open NumberedWindowInternalAuxExchangeMemoStepTargets (unaryAfter)
open NumberedWindowInternalSparsePathEnvelope (applyUnary)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (priorRawRow)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)

def selectedRawRow (Base : Program 2) (R : Program 4) : Program 1 :=
  .composition (scratchRow Base R) ![.projection 0,constantZero 1,constantZero 1]

def RawRankSelectedRow : Prop :=
  ∀ (Base : Program 2) (R : Program 4) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (raw row : OTerm α),
    G B Γ (selectedRawRow Base R) row ![raw] ↔ G B Γ (scratchRow Base R) row ![raw,z,z]

def RawRankColumnLookup : Prop :=
  ∀ (Base : Program 2) (R childProgram : Program 4) (column : Program 1)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (prior old child value : OTerm α),
    G B Γ (scratchTable Base R) old ![prior,z,z] →
    Nonempty (Derivation B Γ (ltF child (suc prior))) →
    G B Γ childProgram child ![prior,old,z,z] →
    (G B Γ (unaryAfter column (priorRawRow childProgram)) value ![prior,old,z,z] ↔
      G B Γ (applyUnary column (selectedRawRow Base R)) value ![child])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackRawRankProjectionTargetsV1
