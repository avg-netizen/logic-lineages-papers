module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedRankReadTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedLowerCoordinatesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedRankObserverProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCompareIntroProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicApplicationShapeObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalOriginalFirstHopCoreProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenNodeProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.GuardedSourceSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalBetaDivisionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalOrderSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestCompositionProof

/-! Frozen targets SHA-256 `966d0397c2ec930ee93a8481c48bf5122252e20dba12708fee824a6f0daa831c`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedRankReadProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalAcceptance (branch constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchElim successorBranchElim successorBranchIntro)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover programCases)
open ID1Completion.InternalControlGraphSupportProof
  (compositionValue projectionValue programRename outputTransport successorValue valueUnique)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalEqualityTestCompositionProof (equalitySelf)
open ID1Completion.InternalOriginalOrderSyntaxProof (addRelabel)
open ID1Completion.InternalBetaDivisionSyntaxProof (mulRelabel)
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (symm cancelSuc sucNeZeroApply)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalAtomicApplicationShape (addressEmitter)
open NumberedWindowInternalAtomicApplicationShapeObjectEmitterProof (addressGraph)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalFreshProbeEmitterObjectTargets (consTerm)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeParsedEmitter (rawLeast)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalFreshProbeProof (optionGraphCases)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalOriginalFirstHopCoreProof (exact_OriginalLiteralAddressReport)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename tripleInputsRename)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalSparsePathEnvelope (applyUnary field)
open NumberedWindowInternalSparsePathEnvelopeOpenNodeProof (packedNode)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (inputsRename unaryRename makeUnary moveReport)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (Accepted compareValues)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (headCode headRank rankTable)
open Paper16AccessibilityMilestoneConstructorRuleRowsCompareIntroProofV2 (compareValueAccepted)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1 (exchangeImageUnaryTape)
open Paper16AccessibilityMilestoneWrappedJoinedLowerCoordinatesProofV1 (exact_SharedConstructorRankReports)
open Paper16AccessibilityMilestoneWrappedJoinedRankObserverProofV1 (exact_NumberedRankAtFilteredLeast)
open Paper16AccessibilityMilestoneWrappedJoinedRankObserverTargetsV1
open Paper16AccessibilityMilestoneWrappedJoinedRankReadTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem addressTermRename {β : Type} (ctx ty raw : OTerm α) (j : α → β) :
    (addressTerm ctx ty raw).relabel j = addressTerm (ctx.relabel j) (ty.relabel j) (raw.relabel j) := by
  simp only [addressTerm,consTerm,pairTerm,addRelabel,mulRelabel,sucRelabel,zRelabel,numeralRename]

private theorem zeroAddress (q : OTerm α) :
    D B Γ (unary zeroContextAddress (addressTerm z z q) q) := by
  apply compositionValue addressEmitter ![constantZero 1,constantZero 1,.projection 0]
    (addressTerm z z q) ![q] ![z,z,q] (addressGraph z z q)
  exact fun i => Fin.cases (constantZeroValue ![q]) (Fin.cases (constantZeroValue ![q])
    (Fin.cases (projectionValue 0 ![q]) (fun k => Fin.elim0 k))) i

private theorem headAt (ctx ty q head : OTerm α) (value : D B Γ (unary (field 0) head q)) :
    D B Γ (unary headCode head (addressTerm ctx ty q)) := by
  obtain ⟨addr⟩ := exact_OriginalLiteralAddressReport (B := B) (Γ := Γ) ctx ty q
  exact makeUnary (field 0) rawLeast head (addressTerm ctx ty q) q value
    ⟨.conjunctionRight (.conjunctionRight (.conjunctionRight addr))⟩

private theorem observedHead (q f k l bs es : OTerm α)
    (packed : D B Γ (ID1Completion.InternalTagArithmeticSyntaxProof.eqn q (labelOutput f k l bs es))) :
    D B Γ (unary headCode f (addressTerm z z q)) := by
  let p := labelOutput f k l bs es
  have literalHead := (packedNode (body := B) (Γ := Γ) (literal 1 5) (numeral 5) [f,k,l,bs,es]
    (literalGraph 5 ![p])).2.1
  exact headAt z z q f (exchangeImageUnaryTape (field 0) p q f (packed.map ID1Completion.InternalTagArithmeticSupportProof.symm) literalHead)

private theorem wrapRank (S : Spine.Signature) (K : List Ty) (q rank : OTerm α)
    (shape : D B Γ (unary (header 5 5) (suc z) q))
    (observed : D B Γ (unary (headRank S K) rank (addressTerm z z q))) :
    D B Γ (unary (numberedRankStamp S K) (suc rank) q) := by
  have v := makeUnary (headRank S K) zeroContextAddress rank q (addressTerm z z q) observed (zeroAddress q)
  have next := makeUnary .succ (selectedRankAtRaw S K) (suc rank) q rank (successorValue ![rank]) v
  exact successorBranchIntro (header 5 5) (constantZero 1) (applyUnary .succ (selectedRankAtRaw S K))
    (suc rank) z ![q] shape next

private theorem readStamp (H P : Program 1) (q value : OTerm α)
    (seen : D B Γ (unary (branch H (constantZero 1) (applyUnary .succ P)) (suc value) q)) :
    D B Γ (unary P value q) := by
  let next := applyUnary .succ P
  apply optionGraphCases H ![q] _
  · intro β j Δ keep none
    rw [inputsRename] at none
    rw [unaryRename]
    have raw := moveReport j Δ keep _ (suc value) q seen
    simp only [sucRelabel] at raw
    have bad := zeroBranchElim H (constantZero 1) next (suc (value.relabel j)) ![q.relabel j] none raw
    obtain ⟨impossible⟩ := valueUnique (constantZero 1) (suc (value.relabel j)) z ![q.relabel j]
      bad (constantZeroValue ![q.relabel j])
    exact ⟨Derivation.explosion (sucNeZeroApply impossible)⟩
  · intro β j Δ n keep yes
    rw [inputsRename] at yes
    rw [unaryRename]
    have known := moveReport j Δ keep _ (suc value) q seen
    simp only [sucRelabel] at known
    let a := q.relabel j
    let v := value.relabel j
    have branch := successorBranchElim H (constantZero 1) next (suc v) n ![a] yes known
    have ran : D B Δ (unary next (suc v) a) := branch
    apply programCases P ![a] (unary P v a)
    intro γ k Θ result stay run
    rw [unaryRename]
    rw [inputsRename] at run
    have observed := moveReport k Θ stay next (suc v) a ran
    simp only [sucRelabel] at observed
    have actual := makeUnary .succ P (suc result) (a.relabel k) result (successorValue ![result]) run
    have eq := valueUnique next (suc result) (suc (v.relabel k)) ![a.relabel k] actual observed
    exact outputTransport P result (v.relabel k) ![a.relabel k] (eq.map cancelSuc) run

private theorem rankInContext (S : Spine.Signature) (K : List Ty) (ctx ty q rank : OTerm α)
    (known : D B Γ (unary (numberedRankStamp S K) (suc rank) q)) :
    D B Γ (unary (headRank S K) rank (addressTerm ctx ty q)) := by
  let H := headRank S K
  let A := addressTerm z z q
  let X := addressTerm ctx ty q
  have raw := readStamp (header 5 5) (selectedRankAtRaw S K) q rank known
  have zero : D B Γ (unary H rank A) := by
    apply compositionRecover H (fun _ : Fin 1 => zeroContextAddress) rank ![q] ![A] raw
    intro i
    obtain rfl := Fin.eq_zero i
    exact zeroAddress q
  apply programCases (field 0) ![q] (unary H rank X)
  intro β j Δ f keep read
  rw [inputsRename] at read
  rw [unaryRename]
  simp only [X,addressTermRename]
  let tmp := addressTerm z z (q.relabel j)
  let actual := addressTerm (ctx.relabel j) (ty.relabel j) (q.relabel j)
  have v := moveReport j Δ keep H rank A zero
  simp only [A,addressTermRename,zRelabel] at v
  apply exact_SharedConstructorRankReports (rankTable S K) B β Δ tmp actual f _
    (headAt z z (q.relabel j) f read) (headAt (ctx.relabel j) (ty.relabel j) (q.relabel j) f read)
  intro γ k Θ r stay one two
  rw [unaryRename]
  have seen := moveReport k Θ stay H (rank.relabel j) tmp v
  have left : D B Θ (unary H r (tmp.relabel k)) := by simpa only [H,headRank] using one
  have right : D B Θ (unary H r (actual.relabel k)) := by simpa only [H,headRank] using two
  have equal := valueUnique H r ((rank.relabel j).relabel k) ![tmp.relabel k] left seen
  exact outputTransport H r ((rank.relabel j).relabel k) ![actual.relabel k] equal right

set_option maxHeartbeats 630000 in
theorem exact_LowerRanksAtFilteredLeast : LowerRanksAtFilteredLeast := by
  intro S K P base T V TV baseM B α Γ ctx ty q r src dst f k l bs es g k' l' bs' es'
    s C Base L headProgram runQ runR fields
  let H := headRank S K
  let x := addressTerm ctx ty src
  let y := addressTerm ctx ty dst
  let a := addressTerm z z q
  let b := addressTerm z z r
  have leftHead := observedHead q f k l bs es fields.qPacked
  have rightHead := outputTransport headCode g f ![b] (fields.head.map ID1Completion.InternalTagArithmeticSupportProof.symm)
    (observedHead r g k' l' bs' es' fields.rPacked)
  apply exact_SharedConstructorRankReports (rankTable S K) B α Γ a b f _ leftHead rightHead
  intro β j Δ rank keep rankQ rankR
  simp only [Accepted,programRename,binaryInputsRename,sucRelabel,zRelabel]
  have rawQ := fields.qLabel.map Derivation.conjunctionLeft
  have rawR := fields.rLabel.map Derivation.conjunctionLeft
  have hQ := moveReport j Δ keep (header 5 5) (suc z) q rawQ
  have hR := moveReport j Δ keep (header 5 5) (suc z) r rawR
  simp only [sucRelabel,zRelabel] at hQ hR
  have leafQ := wrapRank S K (q.relabel j) rank hQ
    (by simpa only [a,addressTermRename,zRelabel,headRank] using rankQ)
  have leafR := wrapRank S K (r.relabel j) rank hR
    (by simpa only [b,addressTermRename,zRelabel,headRank] using rankR)
  have leastQ := renameInto runQ j Δ keep
  have leastR := renameInto runR j Δ keep
  simp only [programRename,tripleInputsRename,sucRelabel] at leastQ leastR
  let c := ctx.relabel j
  let t := ty.relabel j
  have mappedQ := exact_NumberedRankAtFilteredLeast S K P base T V TV baseM B β Δ c t
    (q.relabel j) (src.relabel j) (suc rank) headProgram leastQ leafQ
  have mappedR := exact_NumberedRankAtFilteredLeast S K P base T V TV baseM B β Δ c t
    (r.relabel j) (dst.relabel j) (suc rank) headProgram leastR leafR
  have atQ := rankInContext S K c t (src.relabel j) rank mappedQ
  have atR := rankInContext S K c t (dst.relabel j) rank mappedR
  have found := compareValueAccepted equalityTest H rank rank atR atQ (equalitySelf rank)
  simpa only [Accepted,x,y,addressTermRename,c,t] using found

#print axioms exact_LowerRanksAtFilteredLeast

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedRankReadProofV1
