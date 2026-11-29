module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatBoundedRepackTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatDirectFieldBoundsTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesParserBoundTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatWitnessFuelTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalScratchAppendOpenTargets

/-! The mapped kept and removed addresses come from actual physical source
members and are bounded by the same original canonical address cap. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatEntryBoundsTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open SourceComputabilityFormulaSupportProof (numeral)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalDirectTypedListTargets (parsedPayload)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralTypedMemoLeastLawsProof (memoFilteredLeast)
open NumberedWindowInternalScratchAppendOpenTargets (appendGraph)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneCommonTupleStatBoundedRepackTargetsV1 (entriesBelow)
open Paper16AccessibilityMilestoneCommonTupleStatDirectFieldBoundsTargetsV1 (addressCapTerm)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (addressSlots)
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (guardedChildLeast)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatWitnessFuelTargetsV1 (statTypeCap)

def OpenStatMappedEntryBounds : Prop :=
  ∀ (C Q : Program 3) (Base : Program 4) (s : Settings) (K : List Ty),
    let L := memoFilteredLeast C Base s
    let types := K.map encodeTy
    let slots := addressSlots (guardedChildLeast Q L) types
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (remove : Bool)
      (ctx cap sourceRaw source left right joined mapped : OTerm α),
      D B Γ (unary parsedPayload source sourceRaw) → D B Γ (ltF sourceRaw cap) →
      D B Γ (appendGraph joined left right) →
      D B Γ (programGraph permutation (suc z) ![source,joined]) →
      D B Γ (programGraph slots mapped ![if remove then right else left,ctx]) →
      D B Γ (entriesBelow mapped (addressCapTerm cap ctx (numeral (statTypeCap K))))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatEntryBoundsTargetsV1
