module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFrameMemberTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesInstanceOccurrenceProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2

/-! Frozen target SHA-256 `133b5d4a368b8b41ea7298068f450217d0e6363927d551c9485eb3f2c33d6e6c`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFrameMemberProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixScratchParserTargetsV2 (matrixScratchInputs)
open Paper16AccessibilityMilestoneConstructorCoordinatesInstanceOccurrenceProofV2 (exact_MatrixRawOccurrence)
open Paper16AccessibilityMilestoneConstructorCoordinatesInstanceOccurrenceTargetsV2 (occurrenceBody observations)
open Paper16AccessibilityMilestoneSharedExchangeFrameMemberTargetsV1
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)
open Paper16AccessibilityMilestoneStructuralStackMatrixBoundTargetsV2 (stackMatrixBound)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andI andL andR hyp)

theorem exact_OpenMatrixScratchMemberPreimage : OpenMatrixScratchMemberPreimage := by
  intro H B α Γ raw input depth decoded rawMapped scratchMapped selected goal source parsed present use
  let bound := stackMatrixBound H
  have reports : D B Γ (observations bound input depth raw selected decoded rawMapped scratchMapped) :=
    andI (andL source) (andI (andR source) (andI parsed present))
  obtain ⟨witness⟩ :=
    exact_MatrixRawOccurrence bound B α Γ input depth raw selected decoded rawMapped scratchMapped reports
  let row := occurrenceBody bound input depth decoded selected
  let Δ := row :: Γ.map weaken
  let seed : OTerm (α ⊕ Fin 1) := .var (.inr 0)
  have keep (p : Formula α) (belongs : p ∈ Γ) : p.relabel Sum.inl ∈ Δ :=
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p,belongs,rfl⟩)
  have fields : D B Δ row := hyp
  obtain ⟨done⟩ := use (α ⊕ Fin 1) Sum.inl Δ seed keep (andL fields) (andR fields)
  exact ⟨Derivation.existentialElimination witness done⟩

#print axioms exact_OpenMatrixScratchMemberPreimage

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFrameMemberProofV1
