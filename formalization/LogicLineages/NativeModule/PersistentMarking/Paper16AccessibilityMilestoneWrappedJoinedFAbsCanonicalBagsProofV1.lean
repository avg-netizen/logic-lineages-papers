module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFAbsCanonicalBagsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsArgumentIntroProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeInstHeadSlotsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFAbsExtraOriginProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatCoordinatesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatSortProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectSelectorsProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestPredecessorProof

/-! Frozen target SHA-256 607a1dbb05204872783cfac8ba650bae59985817d7e711cf705c3a9bfb038f80. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFAbsCanonicalBagsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalControlGraphSupportProof (compositionValue)
open ID1Completion.InternalEqualityTest (predecessor)
open ID1Completion.InternalEqualityTestPredecessorProof (predecessorSuccessor)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc)
open NumberedWindowInternalAtomicRefinementObjectSelectorsProof (literalAddress)
open NumberedWindowInternalDirectTypedListTargets (parsedPayload)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralCountEquivalenceProof (exact_LiteralObserverSymmetry)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsArgumentIntroProofV1 (exact_FAbsArgumentsIntro)
open Paper16AccessibilityMilestoneSharedExchangeInstHeadSlotsProofV1 (exact_OpenConstructorSlotValues)
open Paper16AccessibilityMilestoneWrappedJoinedFAbsCanonicalBagsTargetsV1
open Paper16AccessibilityMilestoneWrappedJoinedFAbsExtraOriginProofV1 (exact_FAbsExtraOriginFromMappedAppend)
open Paper16AccessibilityMilestoneWrappedJoinedStatCoordinatesProofV1 (exact_OpenStatCanonicalCoordinate)
open Paper16AccessibilityMilestoneWrappedJoinedStatSortProofV1 (exact_OpenStatSortedPermutation)

attribute [local irreducible] programGraph

private theorem parsePayload {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)} (code raw : OTerm α)
    (held : D B Γ (parserGraph (suc raw) code)) : D B Γ (unary parsedPayload raw code) := by
  apply compositionValue predecessor (Fin.cons parser Fin.elim0) raw ![code] (Fin.cons (suc raw) Fin.elim0)
    (predecessorSuccessor raw)
  intro k
  obtain rfl := Fin.eq_zero k
  exact held

set_option maxHeartbeats 650000 in
theorem exact_OpenFAbsCanonicalBags : OpenFAbsCanonicalBags := by
  intro i Q L types G stable B α Γ ctx srcTy dstTy q r src dst f label bs es extraRaw base old joined fresh
    singleton mapped sorted packed x y positive source target heldSource heldTarget baseParse oldParse newParse streams
  let qx := addressTerm ctx srcTy q
  let qy := addressTerm ctx dstTy r
  have rawQ := (literalAddress (body := B) (Γ := Γ) ctx srcTy q).2.2.2
  have rawR := (literalAddress (body := B) (Γ := Γ) ctx dstTy r).2.2.2
  have left := (exact_OpenConstructorSlotValues B α Γ qx q rawQ).2 f srcTy (suc label) bs es source
  have right := (exact_OpenConstructorSlotValues B α Γ qy r rawR).2 f dstTy label bs extraRaw target
  have atX := exact_OpenStatCanonicalCoordinate i Q L types false stable B α Γ ctx srcTy q src bs base
    (mapped 0) (sorted 0) (packed 0) positive (.inr left.1) heldSource left.2.1 baseParse
    (streams.maps 0) (streams.sorts 0) (streams.repacks 0)
  have atY := exact_OpenStatCanonicalCoordinate i Q L types false stable B α Γ ctx dstTy r dst bs base
    (mapped 0) (sorted 0) (packed 0) positive (.inr right.1) heldTarget right.2.1 baseParse
    (streams.maps 0) (streams.sorts 0) (streams.repacks 0)
  have esX := exact_OpenStatCanonicalCoordinate i Q L types true stable B α Γ ctx srcTy q src es old
    (mapped 1) (sorted 1) (packed 1) positive (.inr left.1) heldSource left.2.2 (parsePayload es old oldParse)
    (streams.maps 1) (streams.sorts 1) (streams.repacks 1)
  have esY := exact_OpenStatCanonicalCoordinate i Q L types true stable B α Γ ctx dstTy r dst extraRaw joined
    (mapped 2) (sorted 2) (packed 2) positive (.inr right.1) heldTarget right.2.2 (parsePayload extraRaw joined newParse)
    (streams.maps 2) (streams.sorts 2) (streams.repacks 2)
  have permX := exact_LiteralObserverSymmetry (sorted 1) (mapped 1)
    (exact_OpenStatSortedPermutation B α Γ (mapped 1) (sorted 1) (streams.sorts 1))
  have permY := exact_LiteralObserverSymmetry (sorted 2) (mapped 2)
    (exact_OpenStatSortedPermutation B α Γ (mapped 2) (sorted 2) (streams.sorts 2))
  have origin := exact_FAbsExtraOriginFromMappedAppend B α Γ (mapped 1) singleton (mapped 2) (sorted 1) (sorted 2)
    fresh streams.inserted streams.appended permX permY
  exact ⟨exact_FAbsArgumentsIntro i G types B α Γ y x fresh (sorted 0) (sorted 2) (sorted 1)
    atX.1 atY.1 esX.1 esY.1 origin, atX.2, atY.2⟩

#print axioms exact_OpenFAbsCanonicalBags

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFAbsCanonicalBagsProofV1
