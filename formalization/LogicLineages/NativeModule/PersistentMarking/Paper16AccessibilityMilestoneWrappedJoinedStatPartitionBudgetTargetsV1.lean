module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatRepackCapTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatEntryBoundsTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatStreamsTargetsV1

/-! The actual kept and removed repacks fit the original key budget.
The added side retains its exact physical input count for the insertion
scan's separate original row budget. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatPartitionBudgetTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralTypedMemoLeastLawsProof (memoFilteredLeast)
open NumberedWindowInternalSparseDirectedRounds (poolLength)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneCommonTupleStatDirectFieldBoundsTargetsV1 (addressCapTerm)
open Paper16AccessibilityMilestoneCommonTupleStatRepeatTargetsV1 (statRepeat)
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (guardedChildLeast)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatWitnessFuelTargetsV1 (statTypeCap)
open Paper16AccessibilityMilestoneWrappedJoinedStatBagsTargetsV1 (PhysicalStatBagReads PhysicalStatBags)
open Paper16AccessibilityMilestoneWrappedJoinedStatStreamsTargetsV1 (StatStreams)

def OpenStatPartitionBudget : Prop :=
  ∀ (C Q : Program 3) (Base : Program 4) (s : Settings) (K : List Ty),
    let L := memoFilteredLeast C Base s
    let G := guardedChildLeast Q L
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
      (ctx cap keys baseRaw targetRaw kept removed added src dst ks rs ads left right : OTerm α)
      (mapped : Fin 7 → OTerm α) (sorted : Fin 2 → OTerm α) (packed : Fin 4 → OTerm α) (goal : Formula α),
      PhysicalStatBagReads B Γ baseRaw targetRaw kept removed added src dst ks rs ads left right →
      PhysicalStatBags B Γ src dst rs left right →
      StatStreams G (K.map encodeTy) B Γ ctx src dst ks rs ads left right mapped sorted packed →
      D B Γ (ltF baseRaw cap) → D B Γ (ltF targetRaw cap) →
      D B Γ (programGraph statRepeat keys ![cap,addressCapTerm cap ctx (numeral (statTypeCap K))]) →
      (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (count : OTerm β),
        (∀ f ∈ Γ, f.relabel j ∈ Δ) →
        D B Δ (unary poolLength count (ads.relabel j)) → D B Δ (ltF count (suc (cap.relabel j))) →
        D B Δ (ltF ((packed 2).relabel j) (suc (keys.relabel j))) →
        D B Δ (ltF ((packed 3).relabel j) (suc (keys.relabel j))) →
        D B Δ (goal.relabel j)) → D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatPartitionBudgetTargetsV1
