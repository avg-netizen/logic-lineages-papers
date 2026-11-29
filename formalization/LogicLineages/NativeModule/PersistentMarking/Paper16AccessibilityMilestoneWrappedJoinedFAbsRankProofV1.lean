module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFAbsRankTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeRankDispatchHeadProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedConstructorRankProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFAbsLabelProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatCountdownSyntaxProofV3
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCompareIntroProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectSelectorsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNumberedLayerOpenDataProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenNodeProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestCompositionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphStepSyntaxProof

/-! Frozen target SHA-256 baa6c6daa41fad9ffa5e2c3a1f046ceeb6b7b6ffa807a2b020b943dd9c81ce50. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFAbsRankProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceBranchProof (successorBranchIntro)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalControlGraphSupportProof (programRename headTransport)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalEqualityTestCompositionProof (equalitySelf)
open ID1Completion.InternalLessThanSupportProof (acceptOfGap)
open ID1Completion.InternalRecursionGraphStepSyntaxProof (conjunctionRename)
open ID1Completion.InternalLessThan (ltTest)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSupportProof (symm refl trans congSuc addSucc addZero)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel suc z sucRelabel zRelabel)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalAtomicRefinementObjectSelectorsProof (literalAddress)
open NumberedWindowInternalCoverNumberedLayerOpenDataProof (numberedRename)
open NumberedWindowInternalCoverNumberedLayerTargets (numberedTerm)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeParsedEmitter (rawLeast)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename tripleInputsRename)
open NumberedWindowInternalSparsePathEnvelope (field)
open NumberedWindowInternalSparsePathEnvelopeOpenNodeProof (packedNode)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (inputsRename unaryRename makeUnary)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (Accepted compareValues labelEarlier)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1
  (headRank rankTable headCode constructorHead numberedHeader ordinaryHeader)
open Paper16AccessibilityMilestoneConstructorRuleRowsCompareIntroProofV2 (compareValueAccepted)
open Paper16AccessibilityMilestoneSharedExchangeRankDispatchHeadProofV1 (exact_RankDispatchSameHead)
open Paper16AccessibilityMilestoneStructuralStackExchangeTermScopeTargetsV1 (packedEndpoint)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andI)
open Paper16AccessibilityMilestoneWrappedJoinedConstructorRankProofV2 (exact_CommonConstructorRankAtLeast)
open Paper16AccessibilityMilestoneWrappedJoinedFAbsLabelProofV1 (exact_FAbsLabelComparisonAtLeast)
open Paper16AccessibilityMilestoneWrappedJoinedFAbsRankTargetsV1
open Paper16AccessibilityMilestoneWrappedJoinedStatCountdownSyntaxProofV3 (addressRename)
open SourceComputabilityFormulaSupportProof (numeral)

attribute [local irreducible] programGraph

private theorem numberedFacts {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
    (ctx ty raw f stamp bs es : OTerm α) (shape : D B Γ (eqn raw (numberedTerm f ty stamp bs es))) :
    D B Γ (unary (header 5 5) (suc z) raw) ∧ D B Γ (unary (field 2) stamp raw) ∧
      D B Γ (unary headCode f (addressTerm ctx ty raw)) := by
  let root := numberedTerm f ty stamp bs es
  have tag : D B Γ (unary (literal 1 5) (numeral 5) root) := literalGraph 5 ![root]
  have introFields := packedNode (literal 1 5) (numeral 5) [f,ty,stamp,bs,es] tag
  have headField : D B Γ (unary (field 0) f raw) :=
    headTransport (field 0) f root raw Fin.elim0 (shape.map symm) introFields.2.1
  have stampField : D B Γ (unary (field 2) stamp raw) :=
    headTransport (field 2) stamp root raw Fin.elim0 (shape.map symm) introFields.2.2.2.1
  have shell : D B Γ (unary (header 5 5) (suc z) raw) :=
    headTransport (header 5 5) (suc z) root raw Fin.elim0 (shape.map symm) introFields.1
  have addressRead := (literalAddress (body := B) (Γ := Γ) ctx ty raw).2.2.2
  exact ⟨shell,stampField,makeUnary (field 0) rawLeast f (addressTerm ctx ty raw) raw headField addressRead⟩

set_option maxHeartbeats 850000 in
theorem exact_OpenFAbsRankAndLabelAtLeast : OpenFAbsRankAndLabelAtLeast := by
  intro S K F Decl DA R TV HV fallback s Pl Tg base V Va H Pex X baseM C Base E L headers
    B α Γ ctx srcTy dstTy q r src dst f label bs es extraRaw x y source target heldSource heldTarget
  let test := compareValues equalityTest (headRank S K)
  let goal := Accepted test y x ⊓ (Accepted labelEarlier y x ⊓ unary constructorHead (suc z) y)
  have left := numberedFacts ctx srcTy q f (suc label) bs es source
  have right := numberedFacts ctx dstTy r f label bs extraRaw target
  have strict : D B Γ (Accepted ltTest label (suc label)) :=
    acceptOfGap label (suc label) z ⟨trans (addSucc label z) (congSuc (addZero label))⟩
  have labels := exact_FAbsLabelComparisonAtLeast s Pex base Tg V TV baseM B α Γ
    ctx srcTy dstTy q r src dst (suc label) label heldSource heldTarget (andI left.1 left.2.1)
    (andI right.1 right.2.1) strict
  apply programCases (headRank S K) ![addressTerm ctx srcTy q] goal
  intro β j Δ rank keep rawRank
  let c := ctx.relabel j
  let sty := srcTy.relabel j
  let tty := dstTy.relabel j
  let srcRaw := q.relabel j
  let dstRaw := r.relabel j
  let a := src.relabel j
  let b := dst.relabel j
  let x' := addressTerm c sty a
  let y' := addressTerm c tty b
  have first : D B Δ (unary (headRank S K) rank (addressTerm c sty srcRaw)) := by
    change D B Δ (programGraph (headRank S K) rank ![addressTerm c sty srcRaw])
    simpa only [inputsRename,addressRename,c,sty,srcRaw] using rawRank
  have headsX := renameInto left.2.2 j Δ keep
  have headsY := renameInto right.2.2 j Δ keep
  simp only [unaryRename,addressRename] at headsX headsY
  have second : D B Δ (unary (headRank S K) rank (addressTerm c tty dstRaw)) :=
    exact_RankDispatchSameHead (rankTable S K) B β Δ (addressTerm c sty srcRaw) (addressTerm c tty dstRaw)
      (f.relabel j) rank headsX headsY first
  have lo := renameInto heldSource j Δ keep
  have hi := renameInto heldTarget j Δ keep
  simp only [programRename,tripleInputsRename,sucRelabel] at lo hi
  have qShape := renameInto source j Δ keep
  have rShape := renameInto target j Δ keep
  simp only [eqnRelabel,numberedRename,sucRelabel] at qShape rShape
  let lift := (exact_CommonConstructorRankAtLeast S K F Decl DA R TV HV fallback headers 5 5 (by simp)).2
  have rankX := lift B β Δ c sty srcRaw a rank
    [f.relabel j,sty,suc (label.relabel j),bs.relabel j,es.relabel j] rfl qShape first lo
  have rankY := lift B β Δ c tty dstRaw b rank
    [f.relabel j,tty,label.relabel j,bs.relabel j,extraRaw.relabel j] rfl rShape second hi
  have ranks : D B Δ (Accepted test y' x') := compareValueAccepted equalityTest (headRank S K)
    rank rank rankY.2 rankX.2 (equalitySelf rank)
  have yRaw := (literalAddress (body := B) (Γ := Δ) c tty b).2.2.2
  have headerY : D B Δ (unary numberedHeader (suc z) y') :=
    makeUnary (header 5 5) rawLeast (suc z) y' b rankY.1 yRaw
  have headY : D B Δ (unary constructorHead (suc z) y') := by
    exact successorBranchIntro numberedHeader ordinaryHeader (literal 1 1) (suc z) z ![y']
      headerY (literalGraph 1 ![y'])
  have labelHere := renameInto labels j Δ keep
  simp only [Accepted,programRename,binaryInputsRename,addressRename,sucRelabel,zRelabel] at labelHere
  have result := andI ranks (andI labelHere headY)
  simpa only [goal,conjunctionRename,Accepted,programRename,binaryInputsRename,addressRename,unaryRename,sucRelabel,zRelabel,
    x,y,x',y',c,sty,tty,a,b] using result

#print axioms exact_OpenFAbsRankAndLabelAtLeast

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFAbsRankProofV1
