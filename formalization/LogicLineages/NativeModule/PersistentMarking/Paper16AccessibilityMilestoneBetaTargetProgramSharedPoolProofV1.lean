module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramSharedPoolTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralEdgeObserversProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralChildGuardEdgeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypedDualMemoProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypedMemoStageProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralBiAuxRawMemoOpenProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedGrammarAuxScratchMeasuredTargets
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLeastOnObserverProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLeastOnEdgeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLeastOnMinimumProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralRoundObserverSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseDecodeSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramSharedPoolProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalControlGraphSupportProof (programRename valueUnique outputTransport headTransport)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z unary)
open NumberedWindowInternalSparseDecodeSyntaxProof (unaryInputsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof (graphRename)
open NumberedWindowInternalSparseScratchMembership (scratchMember)
open NumberedWindowInternalSparseCoverScratch (scratchVertices)
open NumberedWindowInternalSparseScalarEdge (edge4)
open NumberedWindowInternalLiteralBiAuxBaseWindowLiftProof (joinedBiAuxBase)
open NumberedWindowInternalLiteralStrictMeasuredPlainLiftProof (selectedBiAuxExchange)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open NumberedWindowInternalLiteralBiAuxRawMemoOpenProof (biAuxRawMemo)
open NumberedWindowInternalLiteralNormalizedAuxSyntaxProof (unitAuxSyntax)
open NumberedWindowInternalLiteralStrictMeasuredScratchProof (measuredStrictCover)
open NumberedWindowInternalCoverSelectedGrammarAuxScratchMeasuredTargets (chosenMeasure)
open NumberedWindowInternalMeasuredExchangeThinDefinitions (measuredExchange)
open NumberedWindowInternalLiteralTypedMemoUnfoldingProof (recursiveTypedMemo)
open NumberedWindowInternalLiteralTypedDualMemoProof (exact_OpenDualContextMemoCover)
open NumberedWindowInternalLiteralTypedMemoStageProof (typedMemoStage)
open NumberedWindowInternalLiteralEdgeOnCoverProof (KeepsCover exact_OpenPairedEdgeCover)
open NumberedWindowInternalLiteralEdgeObserversProof (exact_OpenEdgeWithObserversCover)
open NumberedWindowInternalLiteralChildGuardEdgeProof (childGuardObservers)
open NumberedWindowInternalLiteralAuxProfileObserversProof
  (unaryObserver exact_OpenUnaryObserverIntro exact_OpenUnaryObserverElim)
open NumberedWindowInternalLiteralLeastOnFixedPointProof (exact_OpenObservedWindow)
open NumberedWindowInternalLiteralLeastOnEdgeProof (exact_OpenLeastOnSeedReport)
open NumberedWindowInternalLiteralLeastOnMinimumProof (exact_OpenLeastOnSeedOrigin)
open NumberedWindowInternalLiteralLeastOnMembersProof (leastOnRename)
open NumberedWindowInternalLiteralLeastOnObserverProof (exact_OpenLiteralSelectedObserverOn)
open NumberedWindowInternalLiteralEnrichedEdgeReversalProof (edgeRename)
open NumberedWindowInternalLiteralRoundObserverTargets (observe Preserves)
open NumberedWindowInternalLiteralRoundObserverSyntaxProof (observeRename)
open Paper16AccessibilityMilestoneBetaTargetProgramSharedPoolTargetsV1

attribute [local irreducible] programGraph

theorem exact_JoinedMemoKeepsCover : JoinedMemoKeepsCover := by
  intro s X base T V TV baseM
  let C := measuredStrictCover V TV baseM
  let Q := joinedAuxiliaryWindow s base T V TV baseM
  let Base := joinedBiAuxBase s X base T V TV baseM
  let selected := selectedBiAuxExchange s X V TV baseM
  let directed := measuredExchange (chosenMeasure baseM) (biAuxRawMemo X (unitAuxSyntax V TV))
  have original := exact_OpenEdgeWithObserversCover C s (edge4 selected Q) childGuardObservers
    (exact_OpenPairedEdgeCover C directed Q s)
  exact exact_OpenDualContextMemoCover C s Base (typedMemoStage Base) original

private theorem scratchPreserves (C : Program 3) (E : Program 4) (s : Settings)
    (cover : KeepsCover C s E) : Preserves E (unaryObserver (scratchVertices C s)) := by
  intro B α Γ ctx ty q r value edge initial
  let P := scratchVertices C s
  have original := exact_OpenUnaryObserverElim P ctx ty q value initial
  apply programCases P ![r] _
  intro β j Δ out keep found
  rw [observeRename]
  rw [unaryInputsRename] at found
  have moved := renameInto edge j Δ keep
  rw [edgeRename] at moved
  have first := renameInto original j Δ keep
  rw [unaryRename] at first
  have same := cover B β Δ (ctx.relabel j) (ty.relabel j) (q.relabel j) (r.relabel j)
    (value.relabel j) out moved first found
  exact exact_OpenUnaryObserverIntro P (ctx.relabel j) (ty.relabel j) (r.relabel j) (value.relabel j)
    (outputTransport P out (value.relabel j) ![r.relabel j] (same.map symm) found)

theorem exact_SameLeastPoolMember : SameLeastPoolMember := by
  intro C E s cover B α Γ ctx ty first second selected scratch leastA leastB poolA
  apply exact_OpenLeastOnSeedReport C E s ctx ty second selected _ leastB
  intro β j Δ poolB members keep report
  rw [graphRename]
  let c := ctx.relabel j
  let t := ty.relabel j
  let a := first.relabel j
  let b := second.relabel j
  let m := selected.relabel j
  let pa := scratch.relabel j
  let P := scratchVertices C s
  let O := unaryObserver P
  have original := renameInto poolA j Δ keep
  rw [unaryRename] at original
  have minA := renameInto leastA j Δ keep
  rw [leastOnRename] at minA
  obtain ⟨right⟩ := report
  let minB := Derivation.conjunctionLeft right
  let rest := Derivation.conjunctionRight right
  let source := Derivation.conjunctionLeft rest
  let pooled := Derivation.conjunctionRight rest
  have stable := scratchPreserves C E s cover
  have atA := exact_OpenLiteralSelectedObserverOn C E s O stable c t a m pa minA
    (exact_OpenUnaryObserverIntro P c t a pa original)
  have atB := exact_OpenLiteralSelectedObserverOn C E s O stable c t b m poolB ⟨minB⟩
    (exact_OpenUnaryObserverIntro P c t b poolB ⟨source⟩)
  have both := valueUnique O poolB pa ![c,t,m] atB atA
  have found := exact_OpenLeastOnSeedOrigin C E s c t b poolB members m ⟨minB⟩ ⟨pooled⟩ ⟨source⟩
  exact headTransport scratchMember (suc z) poolB pa ![b] both found

theorem exact_SeedWindowFromSelected : SeedWindowFromSelected := by
  intro C E s W ends B α Γ ctx ty seed selected least selectedWindow
  apply programCases W ![ctx,ty,seed] _
  intro β j Δ out keep found
  rw [observeRename,sucRelabel,zRelabel]
  rw [tripleInputsRename] at found
  have min := renameInto least j Δ keep
  rw [leastOnRename] at min
  have valid := renameInto selectedWindow j Δ keep
  rw [observeRename,sucRelabel,zRelabel] at valid
  let c := ctx.relabel j
  let t := ty.relabel j
  let q := seed.relabel j
  let m := selected.relabel j
  have now := exact_OpenLiteralSelectedObserverOn C E s W (exact_OpenObservedWindow W E ends)
    c t q m out min found
  have same := valueUnique W out (suc z) ![c,t,m] now valid
  exact outputTransport W out (suc z) ![c,t,q] same found

#print axioms exact_JoinedMemoKeepsCover
#print axioms exact_SameLeastPoolMember
#print axioms exact_SeedWindowFromSelected

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramSharedPoolProofV1

