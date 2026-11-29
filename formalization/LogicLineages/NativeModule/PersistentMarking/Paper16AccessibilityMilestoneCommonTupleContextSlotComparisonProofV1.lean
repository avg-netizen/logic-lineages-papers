module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextSlotComparisonTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextRankProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextSlotReadProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextLabelProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextCompareProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorSlotClassSyntaxProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicAddressReportProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextSlotComparisonProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z sucRelabel zRelabel eqnRelabel)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename tripleInputsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalLiteralAtomicAddressReportProof (renameAddress)
open NumberedWindowInternalCoverNumberedLayerTargets (numberedTerm)
open Paper16AccessibilityMilestoneCommonTupleConstructorSlotTargetsV1 (slotParent)
open Paper16AccessibilityMilestoneCommonTupleConstructorSlotClassSyntaxProofV1 (slotParentRename)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (Accepted labelSame)
open Paper16AccessibilityMilestoneWrappedJoinedContextRankProofV1 (exact_OpenContextSelectedRanks)
open Paper16AccessibilityMilestoneWrappedJoinedContextSlotReadTargetsV1 (constructorHeaderOn)
open Paper16AccessibilityMilestoneWrappedJoinedContextSlotReadProofV1
  (exact_OpenContextPhysicalSlotReads exact_OpenContextSelectedFixedScratch)
open Paper16AccessibilityMilestoneWrappedJoinedContextLabelProofV1 (exact_OpenContextNumberedSameLabel)
open Paper16AccessibilityMilestoneWrappedJoinedContextCompareProofV1 (exact_OpenContextComparison)
open Paper16AccessibilityMilestoneStructuralStackExchangeTermScopeTargetsV1 (packedEndpoint)
open Paper16AccessibilityMilestoneCommonTupleContextSlotComparisonTargetsV1
attribute [local irreducible] programGraph

private def slotFields {α : Type} (numbered extra : Bool)
    (head written stamp fixed moving : OTerm α) : List (OTerm α) :=
  if numbered then
    if extra then [head,written,stamp,fixed,moving] else [head,written,stamp,moving,fixed]
  else [head,moving]

private theorem headerRename {B : Positive (Fin 1)} {α β : Type} {Γ : List (Formula α)}
    (numbered : Bool) (raw : OTerm α) (j : α → β) (Δ : List (Formula β))
    (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ) (held : D B Γ (constructorHeaderOn numbered raw)) :
    D B Δ (constructorHeaderOn numbered (raw.relabel j)) := by
  have result := renameInto held j Δ keep
  cases numbered <;> simpa only [constructorHeaderOn,Bool.false_eq_true,if_false,if_true,
    unaryRename,sucRelabel,zRelabel] using result

set_option maxHeartbeats 1600000 in
theorem exact_OpenActualSlotContextComparison : OpenActualSlotContextComparison := by
  intro S K F Decl DA R TV HV fallback s Pl Tg base V Va H Pex X baseM C Base L headers
    i Q d Co bf ef G types rankEq baseEq extrasEq stable B α Γ numbered extra
    ctx ty q r src dst head written stamp fixed left right active qShape rShape before after descent
  have xReads := exact_OpenContextPhysicalSlotReads B α Γ numbered extra ctx ty q head written stamp fixed left qShape
  have yReads := exact_OpenContextPhysicalSlotReads B α Γ numbered extra ctx ty r head written stamp fixed right rShape
  let tag := if numbered then 5 else 4
  let arity := if numbered then 5 else 2
  let xs := slotFields numbered extra head written stamp fixed left
  let ys := slotFields numbered extra head written stamp fixed right
  have licensed : (tag,arity) ∈ [(4,2),(5,5)] := by cases numbered <;> simp [tag,arity]
  have xLength : xs.length = arity := by cases numbered <;> cases extra <;> rfl
  have yLength : ys.length = arity := by cases numbered <;> cases extra <;> rfl
  have xShape : D B Γ (eqn q (packedEndpoint tag xs)) := by
    cases numbered <;> cases extra <;> exact qShape
  have yShape : D B Γ (eqn r (packedEndpoint tag ys)) := by
    cases numbered <;> cases extra <;> exact rShape
  have label : if active then D B Γ (Accepted labelSame (addressTerm ctx ty dst) (addressTerm ctx ty src)) else True := by
    cases numbered <;> cases extra
    · trivial
    · trivial
    · trivial
    · exact exact_OpenContextNumberedSameLabel s Pex base Tg V TV baseM B α Γ
        ctx ty q r src dst head written stamp fixed left fixed right qShape rShape before after
  apply exact_OpenContextSelectedRanks S K F Decl DA R TV HV fallback headers B α Γ tag arity
    ctx ty q r src dst head xs ys
    (Accepted (Paper16AccessibilityMilestoneConstructorRuleRowsContextReductTargetsV2.constructorContextCheck
      d i G types Co bf ef) (addressTerm ctx ty dst) (addressTerm ctx ty src))
    licensed xLength yLength xShape yShape xReads.2.1 yReads.2.1 before after
  intro β j Δ rank keep rankX rankY targetHead
  have atX := renameInto before j Δ keep
  have atY := renameInto after j Δ keep
  simp only [programRename,tripleInputsRename,sucRelabel] at atX atY
  have fixedX := renameInto xReads.2.2.2 j Δ keep
  have fixedY := renameInto yReads.2.2.2 j Δ keep
  simp only [unaryRename,renameAddress] at fixedX fixedY
  apply exact_OpenContextSelectedFixedScratch i Q L types numbered active stable B β Δ
    (ctx.relabel j) (ty.relabel j) (q.relabel j) (r.relabel j) (src.relabel j) (dst.relabel j)
    ((if numbered then fixed else z).relabel j)
    ((Accepted (Paper16AccessibilityMilestoneConstructorRuleRowsContextReductTargetsV2.constructorContextCheck
      d i G types Co bf ef) (addressTerm ctx ty dst) (addressTerm ctx ty src)).relabel j)
    (headerRename numbered q j Δ keep xReads.1) (headerRename numbered r j Δ keep yReads.1)
    atX atY fixedX fixedY
  intro γ k Ω scratch stay scratchX scratchY
  simp only [Term.relabel_relabel] at scratchX scratchY
  have ranksX := renameInto rankX k Ω stay
  have ranksY := renameInto rankY k Ω stay
  have headY := renameInto targetHead k Ω stay
  simp only [unaryRename,renameAddress,Term.relabel_relabel,sucRelabel,zRelabel] at ranksX ranksY headY
  have moving := renameInto (renameInto descent j Δ keep) k Ω stay
  simp only [Accepted,programRename,binaryInputsRename,sucRelabel,zRelabel,renameAddress,
    Term.relabel_relabel] at moving
  have sameLabel : if active then D B Ω (Accepted labelSame
      (addressTerm (ctx.relabel (k ∘ j)) (ty.relabel (k ∘ j)) (dst.relabel (k ∘ j)))
      (addressTerm (ctx.relabel (k ∘ j)) (ty.relabel (k ∘ j)) (src.relabel (k ∘ j)))) else True := by
    by_cases hActive : active = true
    · simp only [hActive,if_true] at label ⊢
      have h := renameInto (renameInto label j Δ keep) k Ω stay
      simpa only [Accepted,programRename,binaryInputsRename,sucRelabel,zRelabel,renameAddress,
        Term.relabel_relabel] using h
    · simp only [hActive,Bool.false_eq_true,if_false]
  rw [← rankEq] at ranksX ranksY
  have result := exact_OpenContextComparison d G i types Co bf ef active baseEq B γ Ω
    (addressTerm (ctx.relabel (k ∘ j)) (ty.relabel (k ∘ j)) (src.relabel (k ∘ j)))
    (addressTerm (ctx.relabel (k ∘ j)) (ty.relabel (k ∘ j)) (dst.relabel (k ∘ j)))
    (rank.relabel k) scratch ranksX ranksY headY scratchX scratchY sameLabel
    (by
      cases hActive : active <;>
        simp only [hActive,Bool.false_eq_true,if_false,if_true] at moving ⊢ <;>
        simpa only [Accepted,baseEq,extrasEq] using moving)
  simpa only [Accepted,programRename,binaryInputsRename,sucRelabel,zRelabel,renameAddress,
    Term.relabel_relabel] using result

#print axioms exact_OpenActualSlotContextComparison
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextSlotComparisonProofV1
