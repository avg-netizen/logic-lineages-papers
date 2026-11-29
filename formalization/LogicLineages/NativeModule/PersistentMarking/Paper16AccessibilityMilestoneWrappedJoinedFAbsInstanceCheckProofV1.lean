module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFAbsInstanceCheckTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFAbsRankProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFAbsCanonicalBagsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFAbsStreamsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedMemoScratchProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatRemovalProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCompareIntroProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatCountdownSyntaxProofV3
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNumberedLayerOpenDataProof
import LogicLineages.PersistentMarking.NumberedWindowInternalScratchAppendOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestCompositionProof

/-! Frozen target SHA-256 a9e229cdbcee6733f9433958908d2c133b7f8de023b1cd370e8d8426f6bc428f. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFAbsInstanceCheckProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionAccept)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue programRename)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalEqualityTestCompositionProof (equalitySelf)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalListCodecSupportProof (consGraphRename)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel eqnRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCoverNumberedLayerOpenDataProof (numberedRename)
open NumberedWindowInternalDirectTypedListTargets (parsedPayload)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalScratchAppendOpenSyntaxProof (appendRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename tripleInputsRename parserRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (inputsRename unaryRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (coordinateBag)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (Accepted rankSame baseSame labelEarlier)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (constructorHead)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (ConstructorPrograms)
open Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelTargetsV2 (expectedLabelEarlier)
open Paper16AccessibilityMilestoneConstructorRuleRowsCompareIntroProofV2 (compareValueAccepted)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsArgumentTargetsV1 (fAbsArgumentsCheck)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsInstanceTargetsV1
  (fAbsInstanceCheck fAbsInstancePrior fAbsInstanceHead)
open Paper16AccessibilityMilestoneWrappedJoinedFAbsCanonicalBagsProofV1 (exact_OpenFAbsCanonicalBags)
open Paper16AccessibilityMilestoneWrappedJoinedFAbsInstanceCheckTargetsV1
open Paper16AccessibilityMilestoneWrappedJoinedFAbsRankProofV1 (exact_OpenFAbsRankAndLabelAtLeast)
open Paper16AccessibilityMilestoneWrappedJoinedFAbsStreamsProofV1 (exact_OpenFAbsSlotStreams)
open Paper16AccessibilityMilestoneWrappedJoinedFAbsStreamsTargetsV1 (FAbsSlotStreams)
open Paper16AccessibilityMilestoneWrappedJoinedMemoScratchProofV1 (exact_CommonConstructorScratchRows)
open Paper16AccessibilityMilestoneWrappedJoinedStatCountdownSyntaxProofV3 (addressRename)
open Paper16AccessibilityMilestoneWrappedJoinedStatRemovalProofV1 (exact_OpenCommonStatSlotScalars)

attribute [local irreducible] programGraph

private theorem testFromCoordinates (i : Program 1) (G : Program 3) (types : List Nat) (Q : ConstructorPrograms)
    {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)} (x y fresh : OTerm α)
    (ranks : D B Γ (Accepted (rankSame Q) y x)) (bases : D B Γ (Accepted (baseSame Q) y x))
    (labels : D B Γ (Accepted labelEarlier y x)) (head : D B Γ (unary constructorHead (suc z) y))
    (args : D B Γ (programGraph (fAbsArgumentsCheck i G types) (suc z) ![y,x,fresh])) :
    D B Γ (programGraph (fAbsInstanceCheck i G types Q) (suc z) ![y,x,fresh]) := by
  let tapes : Fin 3 → OTerm α := ![y,x,fresh]
  have prior := conjunctionAccept (rankSame Q) (conjunction (baseSame Q) labelEarlier) ![y,x] ranks
    (conjunctionAccept (baseSame Q) labelEarlier ![y,x] bases labels)
  have first : D B Γ (programGraph (fAbsInstancePrior Q) (suc z) tapes) := by
    apply compositionValue (expectedLabelEarlier Q) ![.projection 0,.projection 1] (suc z) tapes ![y,x] prior
    intro k
    exact Fin.cases (projectionValue 0 tapes) (Fin.cases (projectionValue 1 tapes) (fun k => Fin.elim0 k)) k
  have testHead : D B Γ (programGraph fAbsInstanceHead (suc z) tapes) := by
    apply compositionValue constructorHead (fun _ : Fin 1 => .projection 0) (suc z) tapes ![y] head
    intro k
    obtain rfl := Fin.eq_zero k
    exact projectionValue 0 tapes
  exact conjunctionAccept (fAbsInstancePrior Q) (conjunction fAbsInstanceHead (fAbsArgumentsCheck i G types))
    tapes first (conjunctionAccept fAbsInstanceHead (fAbsArgumentsCheck i G types) tapes testHead args)

set_option maxHeartbeats 1050000 in
theorem exact_OpenFAbsSelectedInstanceCheck : OpenFAbsSelectedInstanceCheck := by
  intro S K F Decl DA R TV HV fallback Qc s Pl Tg base V Va H Pex X baseM C Base E L Q cv i G types
    decl headers ranks rankEq baseEq B α Γ ctx srcTy dstTy q r src dst dom arg leastArg f label bs es extraRaw
    old inserted joined x y fresh typedContext source target holdsSource holdsTarget oldParse one splice targetParse child
  let goal := programGraph (fAbsInstanceCheck i G types Qc) (suc z) ![y,x,fresh]
  let stable := (exact_CommonConstructorScratchRows S K F Decl DA R TV HV fallback decl headers).2
  apply programCases parsedPayload ![bs] goal
  intro β j Δ rawBase keep baseParse
  rw [inputsRename] at baseParse
  have oneAt := renameInto one j Δ keep
  have spliceAt := renameInto splice j Δ keep
  have childAt := renameInto child j Δ keep
  simp only [consGraphRename,zRelabel] at oneAt
  rw [appendRename] at spliceAt
  simp only [programRename,binaryInputsRename,fresh,addressRename] at childAt
  apply exact_OpenFAbsSlotStreams G types B β Δ (ctx.relabel j) (dom.relabel j) (arg.relabel j) (leastArg.relabel j)
    rawBase (old.relabel j) (inserted.relabel j) (joined.relabel j) (goal.relabel j) oneAt spliceAt childAt
  intro γ k Ω mapped sorted packed singleton stay streams
  let ren := k ∘ j
  have all (p : Formula α) (h : p ∈ Γ) : p.relabel ren ∈ Ω := by
    simpa only [ren,formulaRelabelComposition] using stay _ (keep p h)
  let c := ctx.relabel ren
  let st := srcTy.relabel ren
  let tt := dstTy.relabel ren
  let a := src.relabel ren
  let b := dst.relabel ren
  let x' := addressTerm c st a
  let y' := addressTerm c tt b
  let u := fresh.relabel ren
  have ctxOK := renameInto typedContext ren Ω all
  simp only [unaryRename,sucRelabel,zRelabel] at ctxOK
  have scalars := exact_OpenCommonStatSlotScalars S K F Decl DA R TV HV fallback ranks B γ Ω c ctxOK
  have qShape := renameInto source ren Ω all
  have rShape := renameInto target ren Ω all
  simp only [eqnRelabel,numberedRename,sucRelabel] at qShape rShape
  have lq := renameInto holdsSource ren Ω all
  have lr := renameInto holdsTarget ren Ω all
  simp only [programRename,tripleInputsRename,sucRelabel] at lq lr
  have input := renameInto baseParse k Ω stay
  simp only [inputsRename,programRename,Term.relabel_relabel] at input
  have leftParse := renameInto oldParse ren Ω all
  have rightParse := renameInto targetParse ren Ω all
  simp only [parserRename,sucRelabel] at leftParse rightParse
  have bags : FAbsSlotStreams G types B Ω c u ![rawBase.relabel k,old.relabel ren,joined.relabel ren]
      mapped sorted packed singleton := by
    simpa only [u,c,fresh,addressRename,tripleInputsRename,ren,Term.relabel_relabel] using streams
  have checked := exact_OpenFAbsCanonicalBags i Q L types stable B γ Ω c st tt (q.relabel ren) (r.relabel ren) a b
    (f.relabel ren) (label.relabel ren) (bs.relabel ren) (es.relabel ren) (extraRaw.relabel ren) (rawBase.relabel k)
    (old.relabel ren) (joined.relabel ren) u singleton mapped sorted packed scalars qShape rShape lq lr
    input leftParse rightParse bags
  obtain ⟨comparison⟩ := exact_OpenFAbsRankAndLabelAtLeast S K F Decl DA R TV HV fallback headers B γ Ω
    c st tt (q.relabel ren) (r.relabel ren) a b (f.relabel ren) (label.relabel ren) (bs.relabel ren)
    (es.relabel ren) (extraRaw.relabel ren) qShape rShape lq lr
  have sameRank : D B Ω (Accepted (rankSame Qc) y' x') := by
    rw [rankSame,rankEq]
    exact ⟨Derivation.conjunctionLeft comparison⟩
  have sameBase : D B Ω (Accepted (baseSame Qc) y' x') := by
    rw [baseSame,baseEq]
    exact compareValueAccepted equalityTest (coordinateBag i G types false) (packed 0) (packed 0)
      checked.2.2 checked.2.1 (equalitySelf (packed 0))
  have other := Derivation.conjunctionRight comparison
  have done := testFromCoordinates i G types Qc x' y' u sameRank sameBase
    ⟨Derivation.conjunctionLeft other⟩ ⟨Derivation.conjunctionRight other⟩ checked.1
  simpa only [goal,programRename,tripleInputsRename,sucRelabel,zRelabel,addressRename,
    formulaRelabelComposition,Term.relabel_relabel,ren,x,y,x',y',c,st,tt,a,b,u] using done

#print axioms exact_OpenFAbsSelectedInstanceCheck

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFAbsInstanceCheckProofV1
