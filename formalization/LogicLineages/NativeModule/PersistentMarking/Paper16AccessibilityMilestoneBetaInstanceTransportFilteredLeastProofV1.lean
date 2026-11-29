module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportFilteredLeastTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicLeastOpenProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralHeaderLeastOpenProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralFullAuxiliaryDecoratorProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralCoveredMemoObservationsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralRoundObserverSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportFilteredLeastProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalControlGraphSupportProof (outputTransport valueUnique)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc)
open NumberedWindowInternalLiteralTypedMemoLeastLawsProof (memoFilteredLeast)
open NumberedWindowInternalLiteralTypedMemoUnfoldingProof (recursiveTypedMemo)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof
  (joinedAuxiliaryWindow exact_OpenJoinedAuxiliaryWindow)
open NumberedWindowInternalLiteralStrictMeasuredScratchProof (measuredStrictCover)
open NumberedWindowInternalLiteralNormalizedAuxSyntaxProof (unitAuxSyntax)
open NumberedWindowInternalLiteralCoveredMemoObservationsProof (exact_OpenCoveredMemoObservations)
open NumberedWindowInternalLiteralCoveredMemoRowSupportProof (coverageReport)
open NumberedWindowInternalLiteralLeastOnFixedPointProof (casesLeastOn)
open NumberedWindowInternalLiteralLeastOnCoverageProof (exact_OpenLeastOnFromCoverage)
open NumberedWindowInternalLiteralPackedLeastOnProof (packedLeastOn leastOnGraph)
open NumberedWindowInternalLiteralRoundObserverTargets (observe)
open NumberedWindowInternalLiteralRoundObserverSyntaxProof (observeRename)
open NumberedWindowInternalLiteralEnrichedEdgeReversalProof (edgeRename)
open NumberedWindowInternalLiteralHeaderLeastGuardProof (headerLeast)
open NumberedWindowInternalLiteralAtomicLeastOpenProof (exact_OpenAtomicLeastReport)
open NumberedWindowInternalLiteralHeaderLeastOpenProof (exact_OpenLiteralHeaderLeastReport)
open NumberedWindowInternalLiteralApplicationLeastDecoratorProof (OpenDecorator)
open NumberedWindowInternalLiteralFullAuxiliaryDecoratorProof
  (fullAuxiliaryDecorator exact_FullAuxiliaryDecoratorOpen)
open Paper16AccessibilityMilestoneBetaInstanceTransportFilteredLeastTargetsV1

attribute [local irreducible] programGraph

theorem exact_FilteredLeastProjection : FilteredLeastProjection := by
  intro C Base s B α Γ ctx ty seed selected held
  let L := packedLeastOn C (recursiveTypedMemo Base) s
  obtain ⟨atoms⟩ := exact_OpenAtomicLeastReport (headerLeast (fullAuxiliaryDecorator L))
    ctx ty seed selected held
  obtain ⟨header⟩ := exact_OpenLiteralHeaderLeastReport (fullAuxiliaryDecorator L)
    ctx ty seed selected ⟨Derivation.conjunctionLeft atoms⟩
  exact exact_FullAuxiliaryDecoratorOpen.erase L B α Γ ctx ty seed selected
    ⟨Derivation.conjunctionLeft header⟩

theorem exact_JoinedWindowCoveredEndpoints : JoinedWindowCoveredEndpoints := by
  intro s base T V TV baseM E windows B α Γ ctx ty a b edge
  let C := measuredStrictCover V TV baseM
  let Q := joinedAuxiliaryWindow s base T V TV baseM
  have atEndpoint (x : OTerm α)
      (window : D B Γ (NumberedWindowInternalSparsePassWindowTargets.windowAt Q ctx ty x)) :
      D B Γ (coverageReport C s ctx x) := by
    have original := ((exact_OpenJoinedAuxiliaryWindow s base T V TV baseM ctx ty x).1 window).2
    obtain ⟨covered⟩ := exact_OpenCoveredMemoObservations C s base T (unitAuxSyntax V TV)
      ctx ty x original
    exact ⟨Derivation.conjunctionLeft covered⟩
  obtain ⟨left,right⟩ := windows B α Γ ctx ty a b edge
  exact ⟨atEndpoint a left, atEndpoint b right⟩

theorem exact_FilteredLeastPreserves : FilteredLeastPreserves := by
  intro C Base s endpoints stable checked B α Γ ctx ty a b value edge held
  let E := recursiveTypedMemo Base
  let LF := memoFilteredLeast C Base s
  obtain ⟨left,_⟩ := endpoints B α Γ ctx ty a b edge
  have existsLeft := exact_OpenLeastOnFromCoverage C E s ctx ty a left
  apply casesLeastOn C E s ctx ty a _ existsLeft
  intro β j Δ selected keep original
  rw [observeRename]
  let c := ctx.relabel j
  let t := ty.relabel j
  let p := a.relabel j
  let q := b.relabel j
  let out := value.relabel j
  have move := renameInto edge j Δ keep
  rw [edgeRename] at move
  have reported := renameInto held j Δ keep
  rw [observeRename] at reported
  have dest : D B Δ (leastOnGraph C E s c t q selected) :=
    stable B β Δ c t p q (suc selected) move original
  have atSource := checked B β Δ c t p selected original
  have atTarget := checked B β Δ c t q selected dest
  have equal := valueUnique LF (suc selected) out ![c,t,p] atSource reported
  exact outputTransport LF (suc selected) out ![c,t,q] equal atTarget

#print axioms exact_FilteredLeastProjection
#print axioms exact_JoinedWindowCoveredEndpoints
#print axioms exact_FilteredLeastPreserves

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportFilteredLeastProofV1

