module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalOrderSyntaxProof

/-! Exact predecessor and earlier-row reports of one physical raw-rank memo. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackRawRankMemoTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparseFieldParser (scratchTable scratchRow)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (priorRawRow)

def RawRankStep : Prop :=
  ∀ (Base : Program 2) (R : Program 4) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (prior old value : OTerm α),
    G B Γ (scratchTable Base R) old ![prior,z,z] →
    (G B Γ R value ![prior,old,z,z] ↔ G B Γ (scratchRow Base R) value ![suc prior,z,z])

def RawRankLookup : Prop :=
  ∀ (Base : Program 2) (R childProgram : Program 4) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (prior old child value : OTerm α),
    G B Γ (scratchTable Base R) old ![prior,z,z] →
    Nonempty (Derivation B Γ (ltF child (suc prior))) →
    G B Γ childProgram child ![prior,old,z,z] →
    (G B Γ (priorRawRow childProgram) value ![prior,old,z,z] ↔
      G B Γ (scratchRow Base R) value ![child,z,z])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackRawRankMemoTargetsV1
