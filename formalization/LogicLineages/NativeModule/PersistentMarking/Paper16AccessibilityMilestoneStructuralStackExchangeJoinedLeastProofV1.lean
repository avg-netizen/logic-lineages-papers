module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeJoinedLeastTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralBiAuxRawMemoOpenProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralEnrichedWindowEndpointsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralEdgeObserversProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralEdgeOnCoverProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSealedWindowProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLeastOnCoverageProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralStrictMeasuredPlainLiftProof
import LogicLineages.PersistentMarking.NumberedWindowInternalMeasuredExchangeThinDefinitions
import LogicLineages.PersistentMarking.NumberedWindowInternalOriginalPairedPackedLeastChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof

/-! The same actual measured E preserves the original complete selected
least report. Frozen target SHA-256
`585f960c0c15c53c249e5a5e22bbac8e2ee9e277e6706fb085ed2023a2fde441`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeJoinedLeastProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalControlGraphSupportProof (outputTransport programRename valueUnique)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc sucRelabel)
open NumberedWindowInternalCoverSelectedGrammarAuxScratchMeasuredTargets (chosenMeasure)
open NumberedWindowInternalLiteralBiAuxRawMemoOpenProof (biAuxRawMemo)
open NumberedWindowInternalLiteralChildGuardEdgeProof (childGuardObservers)
open NumberedWindowInternalLiteralEdgeObserversProof
  (exact_OpenInstalledObserver exact_OpenEdgeWithObserversCover exact_OpenEdgeWithObserversReverses)
open NumberedWindowInternalLiteralEdgeOnCoverProof (exact_OpenPairedEdgeCover exact_OpenPairedEdgeReverses)
open NumberedWindowInternalLiteralEnrichedEdgeReversalProof (edgeRename)
open NumberedWindowInternalLiteralEnrichedWindowEndpointsProof
  (exact_OpenSuiteWindowEndpoints exact_OpenOriginalWindowEndpoints exact_OpenCoveredWindowEndpoints)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (exact_OpenJoinedAuxiliaryWindow)
open NumberedWindowInternalLiteralLeastOnCoverageProof (exact_OpenLeastOnFromCoverage)
open NumberedWindowInternalLiteralLeastOnFixedPointProof (CoveredEndpoints WindowEndpoints casesLeastOn)
open NumberedWindowInternalLiteralNormalizedAuxSyntaxProof (unitAuxSyntax)
open NumberedWindowInternalLiteralPackedLeastOnProof (leastOnGraph)
open NumberedWindowInternalLiteralSealedWindowProof (exact_OpenSealedWindow)
open NumberedWindowInternalLiteralStrictMeasuredPlainLiftProof (selectedBiAuxExchange)
open NumberedWindowInternalLiteralTypedMemoLeastLawsProof (exact_OpenTypedMemoLeastLaws)
open NumberedWindowInternalMeasuredExchangeThinDefinitions (measuredExchange)
open NumberedWindowInternalOriginalPairedPackedLeastChecks
  (exact_OriginalPhysicalCountLength exact_OriginalPhysicalCountStrict)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparseScalarEdge (edge4)
open NumberedWindowInternalStrictAuxWindowTargets (strictAuxWindow)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1 (exchangeImageFork)
open Paper16AccessibilityMilestoneStructuralStackExchangeJoinedLeastTargetsV1
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)

attribute [local irreducible] programGraph

theorem exact_JoinedStructuralLeastLaws : JoinedStructuralLeastLaws := by
  intro s P base T V TV fallback baseM X C W Base E
  let raw := selectedBiAuxExchange s X V TV baseM
  let directed := measuredExchange (chosenMeasure baseM) (biAuxRawMemo X (unitAuxSyntax V TV))
  have baseEnds : WindowEndpoints W Base := exact_OpenSuiteWindowEndpoints W (edge4 raw W) childGuardObservers
    (exact_OpenOriginalWindowEndpoints raw W)
  have covered : CoveredEndpoints C s Base := by
    apply exact_OpenCoveredWindowEndpoints C s W Base baseEnds
    intro B α Γ ctx ty seed held
    have old := ((exact_OpenJoinedAuxiliaryWindow s base T V TV baseM ctx ty seed).mp held).1
    exact ((exact_OpenSealedWindow C s (strictAuxWindow base T) ctx ty seed).1 old).2
  have same := exact_OpenEdgeWithObserversCover C s (edge4 raw W) childGuardObservers
    (exact_OpenPairedEdgeCover C directed W s)
  have reverse := exact_OpenEdgeWithObserversReverses (edge4 raw W) childGuardObservers
    (exact_OpenPairedEdgeReverses C directed W s)
  have guards := exact_OpenInstalledObserver (edge4 raw W) childGuardObservers
  exact ⟨reverse,exact_OpenTypedMemoLeastLaws exact_OriginalPhysicalCountLength exact_OriginalPhysicalCountStrict
    C W s Base guards reverse same covered baseEnds⟩

theorem exact_OpenJoinedStructuralFilteredLeast : OpenJoinedStructuralFilteredLeast := by
  intro s P base T V TV fallback B α Γ ctx ty a b k baseM C Base E L edge selected
  obtain ⟨_,windows,stable,reports⟩ := exact_JoinedStructuralLeastLaws s P base T V TV fallback
  obtain ⟨window,_⟩ := windows B α Γ ctx ty a b edge
  have strict := ((exact_OpenJoinedAuxiliaryWindow s base T V TV baseM ctx ty a).mp window).1
  have covered := ((exact_OpenSealedWindow C s (strictAuxWindow base T) ctx ty a).1 strict).2
  have existsLeast := exact_OpenLeastOnFromCoverage C E s ctx ty a covered
  apply casesLeastOn C E s ctx ty a _ existsLeast
  intro β j Δ witness keep before
  let c := ctx.relabel j
  let t := ty.relabel j
  let x := a.relabel j
  let y := b.relabel j
  let chosen := k.relabel j
  have arc := exchangeImageFork j Δ keep edge
  have old := exchangeImageFork j Δ keep selected
  simp only [edgeRename] at arc
  simp only [programRename,tripleInputsRename,sucRelabel] at old ⊢
  have after : D B Δ (leastOnGraph C E s c t y witness) :=
    stable B β Δ c t x y (suc witness) arc before
  have atSource := reports B β Δ c t x witness before
  have atTarget := reports B β Δ c t y witness after
  have same := valueUnique L (suc witness) (suc chosen) ![c,t,x] atSource old
  exact outputTransport L (suc witness) (suc chosen) ![c,t,y] same atTarget

#print axioms exact_JoinedStructuralLeastLaws
#print axioms exact_OpenJoinedStructuralFilteredLeast

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeJoinedLeastProofV1
