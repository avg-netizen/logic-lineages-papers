module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextMultisetTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextMappedCutProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextMappedPartProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextMovingProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextFinishProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatStreamsEarlierProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatReportScopeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBudgetScopeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatCountdownSyntaxProofV3
import LogicLineages.PersistentMarking.NumberedWindowInternalPullbackSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalScratchAppendOpenSyntaxProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextMultisetProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open ID1Completion.InternalControlGraphSupportProof (programRename emptyRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalListCodecSupportProof (consGraph consGraphRename)
open ID1Completion.InternalOriginalOrderSyntaxProof (orderRename)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalRecursionGraphStepSyntaxProof (consTermRename)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalDirectCoreTargets (dCore)
open NumberedWindowInternalDirectSourcePartitionRawGraphProof (keepThrough)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalFunctionalRawRepack (repack)
open NumberedWindowInternalFunctionalRawRepackProof (repackGraph)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalPullbackSyntaxProof (acceptsRename)
open NumberedWindowInternalScratchAppendOpenSyntaxProof (appendRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (coordinateBag)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (Accepted multisetEarlier)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatWitnessFuelTargetsV1 (statPairFuel)
open Paper16AccessibilityMilestoneWrappedJoinedContextFinishProofV1 (exact_OpenContextFinishMultiset)
open Paper16AccessibilityMilestoneWrappedJoinedContextMappedCutProofV1 (exact_OpenMappedContextCut)
open Paper16AccessibilityMilestoneWrappedJoinedContextMappedPartProofV1 (contextMoveGraph2)
open Paper16AccessibilityMilestoneWrappedJoinedContextMultisetTargetsV1
open Paper16AccessibilityMilestoneWrappedJoinedStatBudgetScopeProofV1 (addressLimitRename)
open Paper16AccessibilityMilestoneWrappedJoinedStatCountdownSyntaxProofV3 (addressRename)
open Paper16AccessibilityMilestoneWrappedJoinedStatMappedBagsTargetsV1 (StatMappedPermutations)
open Paper16AccessibilityMilestoneWrappedJoinedStatReportScopeProofV1 (exact_OpenStatUnaryReports)
open Paper16AccessibilityMilestoneWrappedJoinedStatStreamsEarlierProofV1 (moveBudget)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem unaryTape (a : OTerm α) : (Fin.cons a Fin.elim0 : Fin 1 → OTerm α) = ![a] := by
  funext k
  obtain rfl := Fin.eq_zero k
  rfl

private theorem movePack {β : Type} (raw code : OTerm α)
    (j : α → β) (Δ : List (Formula β)) (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ)
    (read : D B Γ (repackGraph raw code)) : D B Δ (repackGraph (raw.relabel j) (code.relabel j)) := by
  simpa only [repackGraph,programRename,consTermRename,emptyRename] using renameInto read j Δ keep

private theorem moveCut {β : Type} (src dst kept removed added left right : OTerm α)
    (j : α → β) (Δ : List (Formula β)) (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ)
    (held : StatMappedPermutations B Γ src dst kept removed added left right) :
    StatMappedPermutations B Δ (src.relabel j) (dst.relabel j) (kept.relabel j)
      (removed.relabel j) (added.relabel j) (left.relabel j) (right.relabel j) := by
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [sucRelabel,zRelabel] using contextMoveGraph2 permutation (suc z) src left j Δ keep held.sourcePermutation
  · simpa only [sucRelabel,zRelabel] using contextMoveGraph2 permutation (suc z) dst right j Δ keep held.targetPermutation
  · simpa only [appendRename] using renameInto held.sourceAppend j Δ keep
  · simpa only [appendRename] using renameInto held.targetAppend j Δ keep

theorem exact_OpenContextMultisetAtStreams : OpenContextMultisetAtStreams := by
  intro C Q path Base s K i extra B α Γ ctx ty a b cap W F keys rows sourceRaw sourceScratch targetScratch
    childLeft childRight childBefore childAfter cert mapped sorted coordinate T x y types G
    capRun budget parsed sourceBound moving focusCut srcAddr dstAddr srcBound dstBound childPath certBound
  let p := coordinateBag i G types extra
  let goal := Accepted (multisetEarlier (dCore i path permutation) p (statPairFuel C s K)) y x
  apply exact_OpenMappedContextCut G types B α Γ ctx childLeft childRight sourceScratch targetScratch
    childBefore childAfter (mapped 0) (mapped 1) goal focusCut srcAddr dstAddr (moving.physical 0) (moving.physical 1)
  intro β j Δ rawKept kept removed added left right keep _ cuts remCell addCell
  let slots : Fin 2 → OTerm β := ![kept,removed]
  apply exact_OpenStatUnaryReports 2 repack B β Δ slots (goal.relabel j)
  intro γ k Ω raw stay repackRun
  let n := k ∘ j
  have all := keepThrough j k keep stay
  let c := ctx.relabel n
  let t := ty.relabel n
  let cap' := cap.relabel n
  let m0 := (mapped 0).relabel n
  let m1 := (mapped 1).relabel n
  have capAt := contextMoveGraph2 _ cap y x n Ω all capRun
  simp only [x,y,addressRename] at capAt
  have bud := moveBudget K cap ctx W F keys rows n all budget
  have original := renameInto parsed n Ω all
  simp only [unaryRename] at original
  have sourceMap := renameInto (moving.physical 0) n Ω all
  simp only [programRename,binaryInputsRename] at sourceMap
  have rawBound := renameInto sourceBound n Ω all
  rw [orderRename] at rawBound
  have firstCoord := renameInto (moving.canonical 0) n Ω all
  have lastCoord := renameInto (moving.canonical 1) n Ω all
  simp only [unaryRename,addressRename] at firstCoord lastCoord
  have firstSort := renameInto (moving.ordered 0) n Ω all
  have lastSort := renameInto (moving.ordered 1) n Ω all
  simp only [unaryRename] at firstSort lastSort
  have typedA := renameInto (moving.typed 0) n Ω all
  have typedB := renameInto (moving.typed 1) n Ω all
  simp only [unaryRename,sucRelabel,zRelabel] at typedA typedB
  have kp : D B Ω (repackGraph (raw 0) (kept.relabel k)) := by
    simpa only [repackGraph,unary,unaryTape,show slots 0 = kept from rfl] using repackRun 0
  have rp : D B Ω (repackGraph (raw 1) (removed.relabel k)) := by
    simpa only [repackGraph,unary,unaryTape,show slots 1 = removed from rfl] using repackRun 1
  have firstCell := renameInto remCell k Ω stay
  have lastCell := renameInto addCell k Ω stay
  simp only [consGraphRename,sucRelabel,zRelabel,Term.relabel_relabel] at firstCell lastCell
  have cuts' := moveCut ((mapped 0).relabel j) ((mapped 1).relabel j)
    kept removed added left right k Ω stay cuts
  have beforeBound := renameInto srcBound n Ω all
  have afterBound := renameInto dstBound n Ω all
  simp only [orderRename,sucRelabel,addressLimitRename,numeralRename,T] at beforeBound afterBound
  have step := renameInto childPath n Ω all
  simp only [acceptsRename,sucRelabel] at step
  have size := renameInto certBound n Ω all
  rw [orderRename] at size
  have yes := exact_OpenContextFinishMultiset C Q path Base s K i p B γ Ω c t (a.relabel n) (b.relabel n)
    cap' (W.relabel n) (F.relabel n) (keys.relabel n) (rows.relabel n) (sourceRaw.relabel n)
    (sourceScratch.relabel n) ((coordinate 0).relabel n) ((coordinate 1).relabel n) (raw 0) (raw 1)
    m0 m1 ((sorted 0).relabel n) ((sorted 1).relabel n) (kept.relabel k) (removed.relabel k)
    (added.relabel k) (left.relabel k) (right.relabel k) (added.relabel k) (suc (childAfter.relabel n))
    (suc (childBefore.relabel n)) (suc (childAfter.relabel n)) (cert.relabel n)
    capAt bud original sourceMap rawBound firstCoord lastCoord
    (by simpa only [m0,m1,n,Term.relabel_relabel] using cuts')
    firstSort lastSort typedA typedB
    (movePack _ _ n Ω all (moving.packed 0)) (movePack _ _ n Ω all (moving.packed 1))
    kp rp firstCell lastCell lastCell beforeBound afterBound step size
  rw [formulaRelabelComposition]
  simpa only [goal,Accepted,programRename,binaryInputsRename,sucRelabel,zRelabel,x,y,addressRename,n,c,t] using yes

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextMultisetProofV1

#print axioms LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextMultisetProofV1.exact_OpenContextMultisetAtStreams
