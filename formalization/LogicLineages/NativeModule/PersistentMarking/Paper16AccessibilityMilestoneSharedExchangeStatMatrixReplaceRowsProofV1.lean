module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatMatrixReplaceRowsTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixLambdaProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatCountdownSyntaxProofV3
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatKnownInsertRowProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatMatrixTrialProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatTypedOperandsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectSourceParseProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralCountEquivalenceProof
import LogicLineages.PersistentMarking.NumberedWindowInternalScratchAppendOpenChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalScratchAppendOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePassWindowSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.GuardedSourceSyntaxProof

/-! Use the real mapped owner and known terminal at the same scoped
typed image arguments, and keep the original inserted tape and cap. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatMatrixReplaceRowsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF orderRename)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z zRelabel sucRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalDirectWitnessEnvelopeTargets (tripleTerm)
open NumberedWindowInternalDirectTypedListTargets (parsedPayload)
open NumberedWindowInternalLiteralCountEquivalenceProof (exact_LiteralMemberReverse)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalScratchAppendOpenChecks (fromRight)
open NumberedWindowInternalScratchAppendOpenSyntaxProof (appendRename)
open NumberedWindowInternalScratchAppendOpenTargets (appendGraph)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename tripleInputsRename)
open NumberedWindowInternalSparsePassWindowSyntaxProof (windowRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename rawConsRename packedBodyRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof (graphRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixLambdaProofV1 (lexicalReportRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1 (typedArgsPrograms)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (Accepted)
open Paper16AccessibilityMilestoneCommonTupleStatDirectFieldBoundsTargetsV1 (addressCapTerm insertionCapTerm)
open Paper16AccessibilityMilestoneWrappedJoinedStatCountdownSyntaxProofV3 (addressRename)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatWitnessFuelTargetsV1 (statTypeCap)
open Paper16AccessibilityMilestoneSharedExchangeStatKnownInsertRowProofV1 (exact_OpenActualStatKnownInsertRow)
open Paper16AccessibilityMilestoneSharedExchangeStatMatrixTrialProofV1 (exact_OpenStatMatrixTrialImages)
open Paper16AccessibilityMilestoneWrappedJoinedStatTypedOperandsProofV1 (exact_OpenStatTypedRawMember)
open Paper16AccessibilityMilestoneSharedExchangeStatMatrixReplaceRowsTargetsV2

open Paper16AccessibilityMilestoneSharedExchangeSelectSourceParseProofV1 (parsedPayloadReport)
open Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapProofV1 (statLambdaWrapRename)
open Paper16AccessibilityMilestoneWrappedJoinedStatMarkRunTargetsV1 (statTerminalPair)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α β γ : Type} {Γ : List (Formula α)} {Δ : List (Formula β)} {Ω : List (Formula γ)}

private theorem keepTwo {j : α → β} {k : β → γ} (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ)
    (stay : ∀ f ∈ Δ, f.relabel k ∈ Ω) : ∀ f ∈ Γ, f.relabel (k ∘ j) ∈ Ω := by
  intro f h
  simpa only [formulaRelabelComposition] using stay _ (keep f h)

private theorem moveUnary (p : Program 1) (out input : OTerm α) (j : α → β)
    (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ) (h : D B Γ (unary p out input)) :
    D B Δ (unary p (out.relabel j) (input.relabel j)) := by
  simpa only [unaryRename] using renameInto h j Δ keep

private theorem moveBin (p : Program 2) (out input other : OTerm α) (j : α → β)
    (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ) (h : D B Γ (programGraph p out ![input,other])) :
    D B Δ (programGraph p (out.relabel j) ![input.relabel j,other.relabel j]) := by
  simpa only [programRename,binaryInputsRename] using renameInto h j Δ keep

private theorem moveOrder (x y : OTerm α) (j : α → β)
    (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ) (h : D B Γ (ltF x y)) :
    D B Δ (ltF (x.relabel j) (y.relabel j)) := by
  simpa only [orderRename] using renameInto h j Δ keep

private theorem insertionCapRename (cap ctx ty fuel : OTerm α) (j : α → β) :
    (insertionCapTerm cap ctx ty fuel).relabel j =
      insertionCapTerm (cap.relabel j) (ctx.relabel j) (ty.relabel j) (fuel.relabel j) := by
  simp only [insertionCapTerm,tripleTerm,rawConsRename,numeralRename,packedBodyRename,List.map_cons,List.map_nil,
    addressCapTerm,addressRename]

private theorem terminalRename (Decl : Program 1) (q r : OTerm α) (j : α → β) :
    (statTerminalPair Decl q r).relabel j = statTerminalPair Decl (q.relabel j) (r.relabel j) := by
  unfold statTerminalPair Accepted
  rw [show ∀ p q : Formula α, (p ⊔ q).relabel j = p.relabel j ⊔ q.relabel j from fun _ _ => rfl]
  simp only [programRename,binaryInputsRename,sucRelabel,zRelabel]

set_option Elab.async false in
set_option maxHeartbeats 1500000 in
theorem exact_OpenActualStatMatrixReplaceRows : OpenActualStatMatrixReplaceRows := by
  intro S K F Decl DA R TV HV fallback origin leaves Hraw s Pl Tg base V Va H Pex X baseM C Q Base L U cv i Qc
    leaf old middle path decl headers gate hMark hLower M B α Γ arg depth ctx baseRaw targetRaw
    originalRemoved originalAdded src dst ks rs ads left right sourceTypes targetTypes cap W fuel removedKeys
    parsedSource parsedTarget bags tySrc tyDst capSrc capDst scan mapAdded mapRemoved c Wrun Frun map
  have sourceParse := parsedPayloadReport src baseRaw parsedSource
  have targetParse := parsedPayloadReport dst targetRaw parsedTarget
  intro β j Δ seed key goal keep addedMember picked use
  have sourceScan := moveBin _ _ _ _ j keep scan
  rw [sucRelabel,zRelabel] at sourceScan
  have iA := renameInto mapAdded j Δ keep
  have iR := renameInto mapRemoved j Δ keep
  simp only [programRename,tripleInputsRename] at iA iR
  apply exact_OpenStatMatrixTrialImages Decl M B β Δ (arg.relabel j) (depth.relabel j)
    (originalAdded.relabel j) (originalRemoved.relabel j) (ads.relabel j) (rs.relabel j) seed goal
    sourceScan iA iR addedMember
  intro γ k Ω owner binders leafA leafB stay ownerMember wrapA wrapB terminal
  let jk := k ∘ j
  have retained := keepTwo keep stay
  have originalMember : D B Ω (NumberedWindowInternalSparseScratchMembershipTargets.memberGraph (src.relabel jk) owner) := by
    apply exact_LiteralMemberReverse B γ Ω (src.relabel jk) (left.relabel jk) owner
    · simpa only [sucRelabel,zRelabel] using moveBin _ _ _ _ jk retained bags.sourcePermutation
    · apply fromRight (ks.relabel jk) (rs.relabel jk) (left.relabel jk) owner
      · simpa only [appendRename] using renameInto bags.sourceAppend jk Ω retained
      · simpa only [jk,Term.relabel_relabel] using ownerMember
  let Pa := typedArgsPrograms s F Decl DA R TV HV
  have srcTyped : D B Ω
      (Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1.lexicalReport Pa
        (ctx.relabel jk) (baseRaw.relabel jk) (sourceTypes.relabel jk)) := by
    simpa only [Pa,lexicalReportRename] using renameInto tySrc jk Ω retained
  apply exact_OpenStatTypedRawMember S K F Decl DA R TV HV fallback decl B γ Ω (ctx.relabel jk)
    (baseRaw.relabel jk) (src.relabel jk) (sourceTypes.relabel jk) owner (cap.relabel jk) (goal.relabel k)
    (moveUnary parsedPayload src baseRaw jk retained sourceParse) originalMember srcTyped
    (moveOrder baseRaw cap jk retained capSrc)
  intro δ m Ξ ownerTy carry qWindow qBound
  let km := m ∘ k
  let jkm := km ∘ j
  have fromDelta := keepTwo stay carry
  have fromGamma := keepTwo keep fromDelta
  have rawAdded := renameInto addedMember km Ξ fromDelta
  rw [graphRename] at rawAdded
  have targetMember : D B Ξ (NumberedWindowInternalSparseScratchMembershipTargets.memberGraph
      (dst.relabel jkm) (seed.relabel km)) := by
    apply exact_LiteralMemberReverse B δ Ξ (dst.relabel jkm) (right.relabel jkm) (seed.relabel km)
    · simpa only [sucRelabel,zRelabel] using moveBin _ _ _ _ jkm fromGamma bags.targetPermutation
    · apply fromRight (ks.relabel jkm) (ads.relabel jkm) (right.relabel jkm) (seed.relabel km)
      · simpa only [appendRename] using renameInto bags.targetAppend jkm Ξ fromGamma
      · simpa only [jkm,Term.relabel_relabel] using rawAdded
  have dstTyped : D B Ξ
      (Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1.lexicalReport Pa
        (ctx.relabel jkm) (targetRaw.relabel jkm) (targetTypes.relabel jkm)) := by
    simpa only [Pa,lexicalReportRename] using renameInto tyDst jkm Ξ fromGamma
  apply exact_OpenStatTypedRawMember S K F Decl DA R TV HV fallback decl B δ Ξ (ctx.relabel jkm)
    (targetRaw.relabel jkm) (dst.relabel jkm) (targetTypes.relabel jkm) (seed.relabel km) (cap.relabel jkm)
    ((goal.relabel k).relabel m) (moveUnary parsedPayload dst targetRaw jkm fromGamma targetParse)
    targetMember dstTyped (moveOrder targetRaw cap jkm fromGamma capDst)
  intro ε n Λ seedTy persist rWindow rBound
  let ren := n ∘ km
  let whole := ren ∘ j
  let owner' := (owner.relabel m).relabel n
  let seed' := seed.relabel ren
  let ctx' := ctx.relabel whole
  let cap' := cap.relabel whole
  let leftTy := ownerTy.relabel n
  let saved := keepTwo fromDelta persist
  have fromRoot := keepTwo keep saved
  have sameQ : Paper16AccessibilityMilestoneBetaTargetProgramLexicalCoherentFreshTargetsV3.lexicalFreshWindow
      (NumberedWindowArithmeticScalarTargets.fixed S K) F Decl DA R TV HV
      (NumberedWindowInternalCoverNamedLeafMeasureTargets.namedMeasureBase
        (Paper16AccessibilityMilestoneConstructorCoordinatesMeasureTargetsV1.actualTermMeasure fallback)) = Q := rfl
  have qMoved := renameInto qWindow n Λ persist
  rw [windowRename,sameQ] at qMoved
  rw [sameQ] at rWindow
  have qQ : D B Λ (NumberedWindowInternalSparsePassWindowTargets.windowAt Q ctx' leftTy owner') := by
    simpa only [ctx',leftTy,owner',whole,ren,km,jk,Term.relabel_relabel,Function.comp_assoc] using qMoved
  have qLt : D B Λ (ltF owner' cap') := by
    simpa only [owner',cap',whole,ren,km,jk,Term.relabel_relabel,Function.comp_assoc] using
      moveOrder (owner.relabel m) ((cap.relabel jk).relabel m) n persist qBound
  have rQ : D B Λ (NumberedWindowInternalSparsePassWindowTargets.windowAt Q ctx' seedTy seed') := by
    simpa only [ctx',seed',whole,ren,jkm,Term.relabel_relabel,Function.comp_assoc] using rWindow
  have rLt : D B Λ (ltF seed' cap') := by
    simpa only [seed',cap',whole,ren,jkm,Term.relabel_relabel,Function.comp_assoc] using rBound
  have ownerIn := renameInto ownerMember (n ∘ m) Λ (keepTwo carry persist)
  rw [graphRename] at ownerIn
  let mk := n ∘ m
  have recA := renameInto wrapA mk Λ (keepTwo carry persist)
  have recB := renameInto wrapB mk Λ (keepTwo carry persist)
  have terminal' := renameInto terminal mk Λ (keepTwo carry persist)
  rw [statLambdaWrapRename] at recA recB
  rw [terminalRename] at terminal' 
  have selected := moveBin _ _ _ _ ren saved picked
  rw [sucRelabel] at selected
  let rowGoal := goal.relabel ren
  have row : D B Λ rowGoal := by
    apply exact_OpenActualStatKnownInsertRow S K F Decl DA R TV HV fallback origin leaves Hraw decl headers gate hMark hLower
      B ε Λ ctx' owner' seed' leftTy seedTy cap' (W.relabel whole) (fuel.relabel whole)
      (rs.relabel whole) (removedKeys.relabel whole) (key.relabel ren)
      (binders.relabel mk) (leafA.relabel mk) (leafB.relabel mk) rowGoal
      (moveUnary _ _ _ whole fromRoot Wrun) (moveUnary _ _ _ whole fromRoot Frun) qLt rLt
      (by simpa only [ctx',sucRelabel,zRelabel] using moveUnary _ _ _ whole fromRoot c) qQ rQ
    · simpa only [owner',mk,Term.relabel_relabel] using recA
    · simpa only [seed',ren,km,mk,Term.relabel_relabel,Function.comp_assoc] using recB
    · exact terminal' 
    · simpa only [owner',whole,ren,km,Term.relabel_relabel,Function.comp_assoc] using ownerIn
    · simpa only [ctx'] using moveBin _ _ _ _ whole fromRoot map
    · simpa only [ctx',seed',whole,Term.relabel_relabel] using selected
    · intro ζ l M dom cert again domIn pathOK small
      have done := use ζ (l ∘ ren) M dom cert (keepTwo saved again)
        (by simpa only [whole,Term.relabel_relabel,Function.comp_assoc] using domIn)
        (by simpa only [Term.relabel_relabel] using pathOK)
        (by simpa only [ctx',cap',whole,Term.relabel_relabel,Function.comp_assoc,
          insertionCapRename,numeralRename] using small)
      simpa only [rowGoal,formulaRelabelComposition] using done
  simpa only [rowGoal,ren,km,formulaRelabelComposition,Function.comp_assoc] using row

#print axioms exact_OpenActualStatMatrixReplaceRows

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatMatrixReplaceRowsProofV1
