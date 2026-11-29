module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatListCodeBoundsTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatRepeatTargetsV1
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsDefinitions

/-! Bound the original sparse repacking by the exact original count scan. -/
@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatBoundedRepackTargetsV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalClosedPrograms (allBlock)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseDirectedRounds (poolLength)
open NumberedWindowInternalFunctionalRawRepackProof (repackGraph)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneCommonTupleStatRepeatTargetsV1 (statRepeat)

def entriesClause {α : Type} (code cap key : OTerm α) : Formula α :=
  (memberGraph code key).imp (ltF key (suc cap))
def entriesMatrix {α : Type} (code cap : OTerm α) : Formula (α ⊕ Fin 1) :=
  entriesClause (code.relabel Sum.inl) (cap.relabel Sum.inl) (.var (.inr 0))
def entriesBelow {α : Type} (code cap : OTerm α) : Formula α := allBlock (entriesMatrix code cap)

def ScratchEntriesBelowInScope (B : Positive (Fin 1)) {α : Type} (Γ : List (Formula α))
    (code cap : OTerm α) : Prop :=
  ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (key : OTerm β),
    (∀ f ∈ Γ, f.relabel j ∈ Δ) → D B Δ (memberGraph (code.relabel j) key) →
    D B Δ (ltF key (suc (cap.relabel j)))
def OpenEntriesBelow : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (code cap : OTerm α),
    ScratchEntriesBelowInScope B Γ code cap → D B Γ (entriesBelow code cap)
def OpenBoundedRepack : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (code cap count raw bound : OTerm α),
    D B Γ (entriesBelow code cap) → D B Γ (unary poolLength count code) →
    D B Γ (repackGraph raw code) → D B Γ (programGraph statRepeat bound ![count,cap]) →
    D B Γ (ltF raw (suc bound))
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatBoundedRepackTargetsV1
