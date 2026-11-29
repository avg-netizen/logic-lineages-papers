module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatPartitionBudgetTargetsV1

/-! Budget the kept and removed parts of a real contextual cut. There
is one source list, its optional address map, and its exact prepared
permutation. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextCutBudgetTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowScalarAlgorithm (Settings)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalDirectTypedListTargets (parsedPayload)
open NumberedWindowInternalFunctionalRawRepackProof (repackGraph)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralTypedMemoLeastLawsProof (memoFilteredLeast)
open NumberedWindowInternalScratchAppendOpenTargets (appendGraph)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneCommonTupleStatBoundedRepackTargetsV1 (entriesBelow)
open Paper16AccessibilityMilestoneCommonTupleStatDirectFieldBoundsTargetsV1 (addressCapTerm)
open Paper16AccessibilityMilestoneCommonTupleStatRepeatTargetsV1 (statRepeat)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (addressSlots)
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (guardedChildLeast)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatWitnessFuelTargetsV1 (statTypeCap)

def OpenContextPartEntries : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (takeRemoved : Bool)
    (source kept removed joined cap : OTerm α),
    D B Γ (entriesBelow source cap) →
    D B Γ (appendGraph joined kept removed) →
    D B Γ (programGraph permutation (suc z) ![source,joined]) →
    D B Γ (entriesBelow (if takeRemoved then removed else kept) cap)

def OpenContextSourceCutBudget : Prop :=
  ∀ (C Q : Program 3) (Base : Program 4) (s : Settings) (K : List Ty),
    let L := memoFilteredLeast C Base s
    let slots := addressSlots (guardedChildLeast Q L) (K.map encodeTy)
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
      (ctx cap sourceRaw sourceScratch mappedSource kept removed joined rawKept rawRemoved keys : OTerm α),
    D B Γ (unary parsedPayload sourceScratch sourceRaw) → D B Γ (ltF sourceRaw cap) →
    D B Γ (programGraph slots mappedSource ![sourceScratch,ctx]) →
    D B Γ (programGraph permutation (suc z) ![mappedSource,joined]) →
    D B Γ (appendGraph joined kept removed) →
    D B Γ (repackGraph rawKept kept) → D B Γ (repackGraph rawRemoved removed) →
    D B Γ (programGraph statRepeat keys ![cap,addressCapTerm cap ctx (numeral (statTypeCap K))]) →
    D B Γ (ltF rawKept (suc keys) ⊓ ltF rawRemoved (suc keys))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextCutBudgetTargetsV1
