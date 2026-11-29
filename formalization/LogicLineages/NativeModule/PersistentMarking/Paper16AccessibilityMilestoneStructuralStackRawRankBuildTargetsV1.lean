module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackRawRankProjectionTargetsV1

/-! Build a selected physical row from either computed column. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackRawRankBuildTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalAuxExchangeMemoStepTargets (binaryAfter)
open NumberedWindowInternalSparseFieldCell (cellHead cellTail)
open NumberedWindowInternalSparseFieldParser (scratchTable)
open NumberedWindowInternalSparsePair (fieldCons)
open NumberedWindowInternalSparsePathEnvelope (applyUnary)
open Paper16AccessibilityMilestoneStructuralStackRawRankProjectionTargetsV1 (selectedRawRow)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)

def stageColumn (term : Bool) (head tail : Program 4) : Program 4 :=
  if term then head else tail

def rowColumn (term : Bool) : Program 1 := if term then cellHead else cellTail

def OpenRawRankBuild : Prop :=
  ∀ (Base : Program 2) (head tail : Program 4) (term : Bool) (B : Positive (Fin 1))
    (α : Type) (Γ : List (Formula α)) (prior value : OTerm α),
    let R := binaryAfter fieldCons head tail
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (old : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      G B Δ (scratchTable Base R) old ![prior.relabel j,z,z] →
      G B Δ (stageColumn term head tail) (value.relabel j) ![prior.relabel j,old,z,z]) →
    G B Γ (applyUnary (rowColumn term) (selectedRawRow Base R)) value ![suc prior]

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackRawRankBuildTargetsV1
