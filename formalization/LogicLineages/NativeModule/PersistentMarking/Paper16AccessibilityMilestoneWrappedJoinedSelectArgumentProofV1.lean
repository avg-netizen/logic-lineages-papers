module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectArgumentTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesBagsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeInstHeadSlotsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeJoinedLeastProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedMemoScratchProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectChildProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectScratchProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectSlotScalarProofV1
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowOriginalProbeTotalChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectSelectorsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalBetaDivisionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalOrderSyntaxProof

/-! Frozen target SHA-256 521a1c7d383e91baa3b9942fd06c158b583a3f259ba06f63de5b49f7a3c2e9fe. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectArgumentProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open ID1Completion.InternalOriginalOrderSyntaxProof (addRelabel)
open ID1Completion.InternalBetaDivisionSyntaxProof (mulRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowOriginalProbeTotalChecks (exact_FormulaTypeCoding)
open NumberedWindowInternalAtomicRefinementObjectSelectorsProof (literalAddress)
open NumberedWindowInternalFreshProbeDispatchOriginalWindowTargets (sourceWindow)
open NumberedWindowInternalFreshProbeEmitterObjectTargets (consTerm)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralFiniteScalarGuardProof (finiteCodes)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralTypeMembershipTargets (literalMembership)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename tripleInputsRename)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1
  (baseSlots extraSlots childAddress scratchBag)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsProofV1 (exact_BagMemberArgument)
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (guardedChildLeast)
open Paper16AccessibilityMilestoneSharedExchangeInstHeadSlotsProofV1 (exact_OpenConstructorSlotValues)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeJoinedLeastProofV1 (exact_JoinedStructuralLeastLaws)
open Paper16AccessibilityMilestoneWrappedJoinedMemoScratchProofV1 (exact_CommonConstructorScratchRows)
open Paper16AccessibilityMilestoneWrappedJoinedSelectArgumentTargetsV2
open Paper16AccessibilityMilestoneWrappedJoinedSelectChildProofV1 (exact_OpenCoherentChildScanOfTypedLeast)
open Paper16AccessibilityMilestoneWrappedJoinedSelectScratchProofV1 (exact_OpenSelectCandidateScratchMember)
open Paper16AccessibilityMilestoneWrappedJoinedSelectScratchTargetsV1 (PositiveSlotScalars)
open Paper16AccessibilityMilestoneWrappedJoinedSelectSlotScalarProofV1 (exact_OpenTypedPositiveSlotScalar)

attribute [local irreducible] programGraph

private theorem sameCodes (K : List Ty) : finiteCodes (sourceWindow K) = K.map encodeTy := by
  simp only [finiteCodes,sourceWindow,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro τ _
  exact exact_FormulaTypeCoding τ

private theorem addressRename {α β : Type} (ctx ty raw : OTerm α) (j : α → β) :
    (addressTerm ctx ty raw).relabel j = addressTerm (ctx.relabel j) (ty.relabel j) (raw.relabel j) := by
  simp only [addressTerm,consTerm,pairTerm,addRelabel,mulRelabel,sucRelabel,zRelabel,numeralRename]

theorem exact_OpenCommonPhysicalSelectArgument : OpenCommonPhysicalSelectArgument := by
  intro S K F Decl DA R TV HV fallback s Pl Tg base V Va H Pex X baseM C Q Base E L cv i
    decl headers ranks B α Γ ctx ty q w r payload f ann label bs es flag index domains code chosen src picked
    chosenType extra listed origin context typed least parent
  let Gc := guardedChildLeast Q L
  let codes := K.map encodeTy
  let x := addressTerm ctx ty q
  let xSel := addressTerm ctx ty src
  let childTy : OTerm α := numeral chosenType
  let a := addressTerm ctx childTy picked
  let k := pairTerm (numeral 3) (consTerm ctx (consTerm childTy (consTerm picked z)))
  have shape : a = suc k := rfl
  let goal := programGraph
    (Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1.constructorArgument i Gc codes)
    (suc z) ![xSel,a]
  have readings := literalAddress (body := B) (Γ := Γ) ctx ty q
  have data := (exact_OpenConstructorSlotValues B α Γ x q readings.2.2.2).2 f ann (suc label) bs es
    origin.numbered
  let reader := if extra then extraSlots else baseSlots
  let slot := if extra then es else bs
  have read : D B Γ (unary reader slot x) := by
    cases extra
    · exact data.2.1
    · exact data.2.2
  have child : G B Γ (childAddress Gc codes) (suc k) ![ctx,chosen] := by
    rw [← shape]
    exact exact_OpenCoherentChildScanOfTypedLeast S K F Decl DA R TV HV fallback L decl headers
      codes chosenType listed B α Γ ctx chosen picked typed least
  obtain ⟨_,ends,stable,reports⟩ := exact_JoinedStructuralLeastLaws s Pex base Tg V TV fallback
  have scalar : PositiveSlotScalars B Γ i Gc codes ctx := by
    intro β j Δ seed value keep active
    have context' := renameInto context j Δ keep
    change D B Δ ((unary cv (suc z) ctx).relabel j) at context'
    simp only [unaryRename,sucRelabel,zRelabel] at context'
    apply exact_OpenTypedPositiveSlotScalar s cv TV C Q Base (finiteCodes (sourceWindow K))
      ends stable reports (fun B α Γ ty member => (ranks B α Γ ty member).2)
      B β Δ (ctx.relabel j) seed value context'
    rw [sameCodes K]
    exact active
  apply exact_OpenSelectCandidateScratchMember i Gc codes extra B α Γ x ctx slot code chosen k goal
    scalar readings.2.1 read origin.parsed origin.member child
  intro β j Δ bag keep bagRead member
  let c := ctx.relabel j
  let t := ty.relabel j
  let raw := q.relabel j
  let leastRaw := src.relabel j
  have header := renameInto data.1 j Δ keep
  simp only [unaryRename,sucRelabel,zRelabel] at header
  have core := renameInto parent j Δ keep
  simp only [programRename,tripleInputsRename,sucRelabel] at core
  have fromRaw : G B Δ (scratchBag i Gc codes extra) bag ![addressTerm c t raw] := by
    simpa only [G,unary,x,addressRename,c,t,raw] using bagRead
  have canonical := (exact_CommonConstructorScratchRows S K F Decl DA R TV HV fallback decl headers).2
    extra B β Δ c t raw leastRaw bag (Or.inr header) core fromRaw
  have legal : D B Δ (memberGraph bag (a.relabel j)) := by
    rw [shape,sucRelabel]
    exact member
  simp only [goal,programRename,binaryInputsRename,sucRelabel,zRelabel,xSel,addressRename]
  exact exact_BagMemberArgument i Gc codes extra B β Δ (addressTerm c t leastRaw) bag (a.relabel j) canonical legal

#print axioms exact_OpenCommonPhysicalSelectArgument

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectArgumentProofV1
