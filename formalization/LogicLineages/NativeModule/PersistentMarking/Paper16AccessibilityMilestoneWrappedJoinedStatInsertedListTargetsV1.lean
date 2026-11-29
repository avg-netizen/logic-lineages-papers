module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedAddressSlotsTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatRepeatTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalDirectTargetMapIntroTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalFunctionalRawRepackProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseDirectedRoundsDefinitions
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserDefinitions
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalFiniteBlocksDefinitions

/-! Build the original ordered Stat insertion scan. Every actual
positive address slot supplies its chosen literal row. The code bound
uses the actual physical input count, including any skipped slots. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatInsertedListTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalFiniteBlocks (block)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowComputabilityFormulaTargets (accepts)
open NumberedWindowInternalDirectInsertedScanTargets (loopAccept)
open NumberedWindowInternalDirectInsertedTargetsMapTargets (scratchTargets)
open NumberedWindowInternalDirectWitnessEnvelopeTargets (tripleTerm)
open NumberedWindowInternalFunctionalRawRepackProof (repackGraph)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseDirectedRounds (poolLength)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open Paper16AccessibilityMilestoneCommonTupleStatRepeatTargetsV1 (statRepeat)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (addressSlots childAddress)

def PhysicalInsertRowsInScope (B : Positive (Fin 1)) {α : Type} (Γ : List (Formula α))
    (L path : Program 3) (types : List Nat) (ctx added removedKeys rowCap : OTerm α) : Prop :=
  ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (seed key : OTerm β) (goal : Formula β),
    (∀ p ∈ Γ, p.relabel j ∈ Δ) →
    D B Δ (memberGraph (added.relabel j) seed) →
    D B Δ (programGraph (childAddress L types) (suc key) ![ctx.relabel j,seed]) →
    (∀ (γ : Type) (k : β → γ) (Ω : List (Formula γ)) (dom cert : OTerm γ),
      (∀ p ∈ Δ, p.relabel k ∈ Ω) →
      D B Ω (memberGraph ((removedKeys.relabel j).relabel k) dom) →
      D B Ω (accepts path dom cert (suc (key.relabel k))) →
      D B Ω (ltF (tripleTerm 4 (suc (key.relabel k)) dom cert) (suc ((rowCap.relabel j).relabel k))) →
      D B Ω (goal.relabel k)) →
    D B Δ goal

def StatInsertListData {α : Type} (path : Program 3)
    (added mapped removed rowCap rows raw count bound : OTerm α) : Formula α :=
  repackGraph raw rows ⊓
    (loopAccept path rows removed ⊓
      (unary scratchTargets (suc mapped) rows ⊓
        (unary poolLength count added ⊓
          (programGraph statRepeat bound ![count,rowCap] ⊓ ltF raw (suc bound)))))

def StatInsertListRow {α : Type} (path : Program 3)
    (added mapped removed rowCap : OTerm α) : Formula (α ⊕ Fin 4) :=
  StatInsertListData path (added.relabel Sum.inl) (mapped.relabel Sum.inl) (removed.relabel Sum.inl)
    (rowCap.relabel Sum.inl) (.var (.inr 0)) (.var (.inr 1)) (.var (.inr 2)) (.var (.inr 3))

def StatInsertList {α : Type} (path : Program 3)
    (added mapped removed rowCap : OTerm α) : Formula α :=
  block (StatInsertListRow path added mapped removed rowCap)

def OpenConstructedStatInsertList : Prop :=
  ∀ (L path : Program 3) (types : List Nat) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx added mapped removed removedKeys rowCap : OTerm α),
    PhysicalInsertRowsInScope B Γ L path types ctx added removedKeys rowCap →
    D B Γ (unary parser (suc removedKeys) removed) →
    D B Γ (programGraph (addressSlots L types) mapped ![added,ctx]) →
    D B Γ (StatInsertList path added mapped removed rowCap)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatInsertedListTargetsV1
