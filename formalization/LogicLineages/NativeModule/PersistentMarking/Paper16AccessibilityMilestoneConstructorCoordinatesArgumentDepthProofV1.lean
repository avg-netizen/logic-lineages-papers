module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesArgumentDepthTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesArgumentProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesScratchOriginProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesRawSlotBoundProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesChildProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectSelectorsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldCellSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesArgumentDepthProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalOriginalOrderSyntaxProof (orderRename)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc sucRelabel zRelabel eqnRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalAtomicRefinementObjectSelectorsProof (literalAddress)
open NumberedWindowInternalFreshProbeParsedEmitter (rawLeast)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralTypedMemoLeastLawsProof (memoFilteredLeast)
open NumberedWindowInternalSparseFieldCellSyntaxProof (moveUnary)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody rawConsRename packedBodyRename unaryRename)
open Paper16AccessibilityMilestoneConstructorCoordinatesArgumentProofV2 (exact_ConstructorArgumentCases)
open Paper16AccessibilityMilestoneConstructorCoordinatesChildProofV1 (exact_ConstructorChildAddressCases)
open Paper16AccessibilityMilestoneConstructorCoordinatesScratchOriginProofV1 (exact_ConstructorScratchSlotOrigin)
open Paper16AccessibilityMilestoneConstructorCoordinatesRawSlotBoundProofV1 (exact_RawConstructorSlotBound)
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastProofV1 (exact_GuardedChildLeastRows)
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (guardedChildLeast)
open Paper16AccessibilityMilestoneConstructorCoordinatesArgumentDepthTargetsV1
open Paper16AccessibilityMilestoneRawDepthChildProofV1 (exact_FilteredLeastChildDepth)
open Paper16AccessibilityMilestoneRawDepthTargetsV3 (rawDepthAt)

attribute [local irreducible] programGraph

private theorem depthRename {α β : Type} (n x : OTerm α) (j : α → β) :
    (rawDepthAt n x).relabel j = rawDepthAt (n.relabel j) (x.relabel j) := by
  simp only [rawDepthAt,programRename,sucRelabel,zRelabel,binaryInputsRename]

private theorem numeralRename {α β : Type} (n : Nat) (j : α → β) :
    (numeral n : OTerm α).relabel j = (numeral n : OTerm β) := by
  induction n with
  | zero => exact zRelabel j
  | succ n ih =>
    change (suc (numeral n : OTerm α)).relabel j = suc (numeral n : OTerm β)
    rw [sucRelabel,ih]

private theorem shapeRename {B : Positive (Fin 1)} {α β : Type}
    {Γ : List (Formula α)} {Δ : List (Formula β)} (raw : OTerm α) (j : α → β)
    (keep : ∀ p ∈ Γ, p.relabel j ∈ Δ) (shape : ConstructorPackedShape (B := B) Γ raw) :
    ConstructorPackedShape (B := B) Δ (raw.relabel j) := by
  rcases shape with ⟨f,b,shape⟩ | ⟨f,t,k,b,e,shape⟩
  · exact Or.inl ⟨f.relabel j,b.relabel j,by
      simpa only [eqnRelabel,rawConsRename,numeralRename,packedBodyRename,List.map_cons,List.map_nil]
        using renameInto shape j Δ keep⟩
  · exact Or.inr ⟨f.relabel j,t.relabel j,k.relabel j,b.relabel j,e.relabel j,by
      simpa only [eqnRelabel,rawConsRename,numeralRename,packedBodyRename,List.map_cons,List.map_nil]
        using renameInto shape j Δ keep⟩

theorem exact_ConstructorArgumentDepth : ConstructorArgumentDepth := by
  intro C Base s Q i types B α Γ n x a raw depth rawRead shape head
  let L := memoFilteredLeast C Base s
  let checked := guardedChildLeast Q L
  apply exact_ConstructorArgumentCases i checked types B α Γ x (suc a) (rawDepthAt n (suc a)) head
  intro extras β j Δ scratch keep output member
  rw [depthRename,sucRelabel]
  let X := x.relabel j
  let A := a.relabel j
  let P := raw.relabel j
  let N := n.relabel j
  have d := renameInto depth j Δ keep
  rw [depthRename,sucRelabel] at d
  have r := renameInto rawRead j Δ keep
  rw [unaryRename] at r
  have sh := shapeRename raw j keep shape
  rw [sucRelabel] at member
  apply exact_ConstructorScratchSlotOrigin i checked types extras B β Δ X scratch (suc A)
    (rawDepthAt N (suc A)) output member
  intro γ k Θ ctx seeds seed keep' _ parsed seedMember child
  rw [depthRename,sucRelabel]
  let X' := X.relabel k
  let A' := A.relabel k
  let P' := P.relabel k
  let N' := N.relabel k
  have d' := renameInto d k Θ keep'
  rw [depthRename,sucRelabel] at d'
  have r' := renameInto r k Θ keep'
  rw [unaryRename] at r'
  have sh' := shapeRename P k keep' sh
  have rows := exact_RawConstructorSlotBound B γ Θ extras X' P' seeds seed r' parsed seedMember
  have bound := match sh' with
    | Or.inl ⟨f,b,eq⟩ => rows.1 f b eq
    | Or.inr ⟨f,t,l,b,e,eq⟩ => rows.2 f t l b e eq
  rw [sucRelabel] at child
  apply exact_ConstructorChildAddressCases checked types B γ Θ ctx seed A' (rawDepthAt N' (suc A')) child
  intro η l E ty childRaw _ keep'' selected eq
  rw [depthRename,sucRelabel]
  let childAddress := suc (A'.relabel l)
  let childCtx := ctx.relabel l
  let childSeed := seed.relabel l
  let childType : OTerm η := numeral ty
  have earlier := renameInto bound l E keep''
  rw [orderRename] at earlier
  have parent := renameInto r' l E keep''
  rw [unaryRename] at parent
  have old := renameInto d' l E keep''
  rw [depthRename, sucRelabel] at old
  have sel := ((exact_GuardedChildLeastRows Q L B η E ![childCtx,childType,childSeed]
    childRaw).mp selected).2
  have known := (literalAddress (body := B) (Γ := E) childCtx childType childRaw).2.2.2
  have actual := moveUnary rawLeast childRaw (addressTerm childCtx childType childRaw) childAddress
    (eq.map symm) known
  exact exact_FilteredLeastChildDepth C Base s B η E (N'.relabel l) (X'.relabel l) childAddress
    childCtx childType childSeed childRaw (P'.relabel l) old parent actual sel earlier

#print axioms exact_ConstructorArgumentDepth

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesArgumentDepthProofV1
