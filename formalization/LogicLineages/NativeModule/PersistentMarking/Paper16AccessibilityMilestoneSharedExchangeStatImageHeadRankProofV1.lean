module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatImageHeadTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeRankDispatchHeadProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatRankObjectProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectSelectorsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenNodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof

/-! Frozen target SHA-256 f91fe018509fa0a8a34966167210a2783db448b89174768573981ea2d3f555ac. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatImageHeadRankProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z zRelabel)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalAtomicRefinementObjectSelectorsProof (literalAddress)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeParsedEmitter (rawLeast)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelope (field)
open NumberedWindowInternalSparsePathEnvelopeOpenNodeProof (packedNode)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (makeUnary moveReport)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (headCode rankTable headRank)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput markInput)
open Paper16AccessibilityMilestoneSharedExchangeRankDispatchHeadProofV1 (exact_RankDispatchSameHead)
open Paper16AccessibilityMilestoneSharedExchangeStatImageHeadTargetsV1
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1 (exchangeImageUnaryTape)
open Paper16AccessibilityMilestoneWrappedJoinedStatRankObjectProofV1 (exact_OpenPhysicalStatRank)
open SourceComputabilityFormulaSupportProof (numeral)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem readNumberedHead (raw f ann label bs es : OTerm α)
    (shape : D B Γ (eqn raw (labelOutput f ann label bs es))) :
    D B Γ (unary (field 0) f raw) := by
  let q := labelOutput f ann label bs es
  have node := (packedNode (body := B) (Γ := Γ) (literal 1 5) (numeral 5)
    [f,ann,label,bs,es] (literalGraph 5 ![q])).2.1
  exact exchangeImageUnaryTape (field 0) q raw f (shape.map symm) node

private theorem readOrdinaryHead (raw g args : OTerm α)
    (shape : D B Γ (eqn raw (markInput g args))) :
    D B Γ (unary (field 0) g raw) := by
  let r := markInput g args
  have node := (packedNode (body := B) (Γ := Γ) (literal 1 4) (numeral 4)
    [g,args] (literalGraph 4 ![r])).2.1
  exact exchangeImageUnaryTape (field 0) r raw g (shape.map symm) node

private theorem headAt (raw head : OTerm α) (read : D B Γ (unary (field 0) head raw)) :
    D B Γ (unary headCode head (addressTerm z z raw)) :=
  makeUnary (field 0) rawLeast head (addressTerm z z raw) raw read
    (literalAddress (body := B) (Γ := Γ) z z raw).2.2.2

theorem exact_OpenStatImageHeadRank : OpenStatImageHeadRank := by
  intro S K B α Γ q payload r left right f ann label base extras g args imageBase imageExtras imageArgs
    goal oldQ oldR newQ newR member original use
  have beforeQ := readNumberedHead q f ann (suc label) base extras oldQ
  have beforeR := readOrdinaryHead r g args oldR
  have afterQ := readNumberedHead left f ann (suc label) imageBase imageExtras newQ
  have afterR := readOrdinaryHead right g imageArgs newR
  apply exact_OpenPhysicalStatRank S K B α Γ z z q payload r f ann (suc label) base extras g args
    goal oldQ oldR member original
  intro β j Δ sourceRank targetRank keep source target equality
  let x := addressTerm z z (q.relabel j)
  let y := addressTerm z z (r.relabel j)
  let nx := addressTerm z z (left.relabel j)
  let ny := addressTerm z z (right.relabel j)
  have sourceAt : D B Δ (unary (headRank S K) sourceRank x) := by
    simpa only [x,zRelabel] using source
  have targetAt : D B Δ (unary (headRank S K) targetRank y) := by
    simpa only [y,zRelabel] using target
  have atQ : D B Δ (unary headCode (f.relabel j) x) :=
    headAt (q.relabel j) (f.relabel j) (moveReport j Δ keep (field 0) f q beforeQ)
  have atR : D B Δ (unary headCode (g.relabel j) y) :=
    headAt (r.relabel j) (g.relabel j) (moveReport j Δ keep (field 0) g r beforeR)
  have atLeft : D B Δ (unary headCode (f.relabel j) nx) :=
    headAt (left.relabel j) (f.relabel j) (moveReport j Δ keep (field 0) f left afterQ)
  have atRight : D B Δ (unary headCode (g.relabel j) ny) :=
    headAt (right.relabel j) (g.relabel j) (moveReport j Δ keep (field 0) g right afterR)
  have imageQ := exact_RankDispatchSameHead (rankTable S K) B β Δ x nx (f.relabel j)
    sourceRank atQ atLeft sourceAt
  have imageR := exact_RankDispatchSameHead (rankTable S K) B β Δ y ny (g.relabel j)
    targetRank atR atRight targetAt
  exact use β j Δ sourceRank targetRank keep imageQ imageR equality

#print axioms exact_OpenStatImageHeadRank

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatImageHeadRankProofV1
