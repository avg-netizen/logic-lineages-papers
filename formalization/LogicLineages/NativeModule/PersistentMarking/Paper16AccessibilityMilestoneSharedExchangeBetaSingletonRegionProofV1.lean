module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaSingletonRegionTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaSingletonIndexProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonInterchangeRunsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonInterchangeIndexSupportProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonInterchangeInnerHitProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonInterchangeOuterHitProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenAboveSentenceProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaSingletonRegionProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSupportProof (congTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel suc z sucRelabel zRelabel liftBind varBind)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundInstance)
open NumberedWindowInternalLiteralSingletonBoundOpenAboveSentenceProof (boundTermSubst)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (boundTerm)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1 (matrixColumnReportRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonInterchangeRunsProofV1 (exact_OpenSingletonInterchangeNonhits)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonInterchangeIndexSupportProofV1
  (exact_InterchangeRunsRename exact_InterchangeRunsRetape)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonInterchangeInnerHitProofV1
  (exact_OpenLexicalSingletonInterchangeInnerHit)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonInterchangeOuterHitProofV1
  (exact_OpenLexicalSingletonInterchangeOuterHit)
open Paper16AccessibilityMilestoneSharedExchangeBetaSingletonIndexTargetsV2
open Paper16AccessibilityMilestoneSharedExchangeBetaSingletonIndexProofV1 (exact_OpenSingletonIndexRegion)
open Paper16AccessibilityMilestoneSharedExchangeBetaSingletonRegionTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem moveBound (ty i k : OTerm α) (same : D B Γ (eqn i k)) :
    D B Γ (eqn (namedTerm 1 ty i) (namedTerm 1 ty k)) := by
  obtain ⟨eq⟩ := same
  let motive : OTerm (α ⊕ Fin 1) := boundTerm (ty.relabel Sum.inl) (.var (.inr 0))
  have result := congTerm motive eq
  change D B Γ (eqn (boundTerm ty i) (boundTerm ty k))
  exact ⟨by simpa only [motive,boundTermSubst,liftBind,varBind] using result⟩

set_option maxHeartbeats 320000 in
theorem exact_OpenLexicalSingletonRegionCompare : OpenLexicalSingletonRegionCompare := by
  intro F Decl TV HV B α Γ outside inside mapped offset binder ty index first left second right V H amount
    outsideOK insideOK mappedOK mappedRun observed
  refine exact_OpenSingletonIndexRegion B α Γ offset binder index (eqn left right) ?_
  intro β j Δ keep region
  let a := outside.relabel j
  let b := inside.relabel j
  let m := mapped.relabel j
  let o := offset.relabel j
  let d := binder.relabel j
  let t := ty.relabel j
  let i := index.relabel j
  let low := OrdinaryArithmetic.addTerm o d
  let fi := first.relabel j
  let le := left.relabel j
  let se := second.relabel j
  let ri := right.relabel j
  have runs := exact_InterchangeRunsRename H outside inside mapped offset binder ty index first left second right
    observed j Δ keep
  have outsideAt : D B Δ (unary V (suc z) a) := by
    simpa only [unaryRename,sucRelabel,zRelabel] using renameInto outsideOK j Δ keep
  have insideAt : D B Δ (unary V (suc z) b) := by
    simpa only [unaryRename,sucRelabel,zRelabel] using renameInto insideOK j Δ keep
  have mappedAt : D B Δ (unary V (suc z) m) := by
    simpa only [unaryRename,sucRelabel,zRelabel] using renameInto mappedOK j Δ keep
  have link : D B Δ (matrixColumnReport true (boundInstance H) a o b m) := by
    simpa only [matrixColumnReportRename] using renameInto mappedRun j Δ keep
  have misses := exact_OpenSingletonInterchangeNonhits H B β Δ a b m low (suc low) d t i fi le se ri runs
  rw [eqnRelabel]
  cases region with
  | earlier small lowBound highBound =>
    exact misses.1 small lowBound highBound
  | binderHit same =>
    have atHit := exact_InterchangeRunsRetape H a b m low (suc low) d (namedTerm 1 t i) (namedTerm 1 t d)
      fi le se ri runs (moveBound t i d same)
    exact exact_OpenLexicalSingletonInterchangeInnerHit F Decl TV HV B β Δ a b m o d t fi le se ri
      outsideAt insideAt mappedAt link atHit
  | between pred good eq predBelow below =>
    exact misses.2.1 pred good eq predBelow below
  | outerHit same good =>
    have atHit := exact_InterchangeRunsRetape H a b m low (suc low) d (namedTerm 1 t i) (namedTerm 1 t (suc low))
      fi le se ri runs (moveBound t i (suc low) same)
    exact exact_OpenLexicalSingletonInterchangeOuterHit F Decl TV HV B β Δ a b m low d t fi le se ri
      outsideAt good atHit
  | later pred prev strict high eq predEq lowPred depthPred =>
    exact misses.2.2 pred prev strict high eq predEq lowPred depthPred

#print axioms exact_OpenLexicalSingletonRegionCompare

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaSingletonRegionProofV1
