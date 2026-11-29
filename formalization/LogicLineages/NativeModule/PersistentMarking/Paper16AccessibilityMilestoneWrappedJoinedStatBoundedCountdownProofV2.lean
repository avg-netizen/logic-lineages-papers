module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBoundedCountdownTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBoundedPositiveProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBoundedSyntaxProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatCountdownSyntaxProofV3
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicApplicationShapeObjectControlProof
import LogicLineages.PersistentMarking.NumberedWindowInternalOriginalFirstHopCoreProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalOrderProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalQuotientComparisonProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSquareRootArithmeticSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

/-! Frozen target d170eb0d. The actual positive fold is installed in the
original address checker with the same context and type guards. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBoundedCountdownProofV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAdditionLawsProof (add)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalOriginalOrderProof (orderCases)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF addRelabel)
open ID1Completion.InternalSquareRootArithmeticSupportProof (orderLeft)
open ID1Completion.InternalQuotientComparisonProof (equalToNext)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm)
open NumberedWindowInternalAtomicApplicationShapeObjectControlProof (acceptsGraph)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePositiveHeadDecompositionTargets (positiveAt)
open NumberedWindowInternalSparsePositiveOutputTargets (args5)
open NumberedWindowInternalOriginalFirstHopCoreProof (exact_OriginalLiteralAddressReport exact_OriginalAddressAtIntro)
open NumberedWindowInternalParameterizedAddressPositive (exact_OriginalAddressAt)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalSparsePositiveFold (positive)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatChildPathTargetsV1 (statChildPath)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andL andR)
open Paper16AccessibilityMilestoneWrappedJoinedStatBoundedCountdownTargetsV2
open Paper16AccessibilityMilestoneWrappedJoinedStatBoundedPositiveProofV2 (exact_OpenStatBoundedPositiveCountdown)
open Paper16AccessibilityMilestoneWrappedJoinedStatBoundedSyntaxProofV1 (boundedCases)
open Paper16AccessibilityMilestoneWrappedJoinedStatCountdownSyntaxProofV3 (stampRename moveStamp)

attribute [local irreducible] programGraph

theorem exact_OpenStatBoundedLowerCountdown : OpenStatBoundedLowerCountdown := by
  intro i cv tv middle L observer B α Γ c t f u bs es low high src dst H goal raw path choose one
    goodC goodT strict start last use
  apply orderCases Γ low high goal strict
  intro β j Δ extra keep order
  let cc := c.relabel j
  let tt := t.relabel j
  let ff := f.relabel j
  let uu := u.relabel j
  let bs' := bs.relabel j
  let es' := es.relabel j
  let low' := low.relabel j
  let X := src.relabel j
  let Y := dst.relabel j
  let top := high.relabel j
  let HH := H.relabel j
  have got := renameInto start j Δ keep
  rw [stampRename] at got
  have start' := moveStamp observer cc tt ff uu bs' es' (high.relabel j) (add low' (suc extra)) X
    (order.map symm) got
  have last' := renameInto last j Δ keep
  rw [stampRename] at last'
  have choose' : Paper16AccessibilityMilestoneWrappedJoinedStatCountdownTargetsV2.StampLeastInScope
      B Δ observer cc tt ff uu bs' es' := by
    intro γ k Ω n next stay cont
    let ren := k ∘ j
    have accumulated (p : Formula α) (hp : p ∈ Γ) : p.relabel ren ∈ Ω := by
      simpa only [ren,formulaRelabelComposition] using stay _ (keep p hp)
    apply choose γ ren Ω n next accumulated
    intro δ l Ψ out retain known
    exact cont δ l Ψ out retain
      (by simpa only [cc,tt,ff,uu,bs',es',ren,Term.relabel_relabel] using known)
  have one' : BoundedLowerOneInScope B Δ observer raw L cc tt ff uu bs' es' top HH := by
    intro γ k Ω n a b next stay first second limited cont
    let ren := k ∘ j
    have accumulated (p : Formula α) (hp : p ∈ Γ) : p.relabel ren ∈ Ω := by
      simpa only [ren,formulaRelabelComposition] using stay _ (keep p hp)
    apply one γ ren Ω n a b next accumulated
    · simpa only [cc,tt,ff,uu,bs',es',ren,Term.relabel_relabel] using first
    · simpa only [cc,tt,ff,uu,bs',es',ren,Term.relabel_relabel] using second
    · simpa only [top,ren,Term.relabel_relabel] using limited
    intro δ l Ψ q w r retain calls bound
    exact cont δ l Ψ q w r retain
      (by simpa only [cc,tt,ren,Term.relabel_relabel] using calls)
      (by simpa only [HH,ren,Term.relabel_relabel] using bound)
  have within : D B Δ (ltF (add low' (suc extra)) (suc top)) := by
    obtain ⟨rise⟩ := order
    exact ⟨orderLeft _ (symm rise) (equalToNext (refl top))⟩
  have literalPath := exact_OpenStatBoundedPositiveCountdown observer raw L B β Δ cc tt ff uu bs' es' low'
    extra X Y top HH choose' one' start' within last'
  apply boundedCases raw L cc tt X Y (suc extra) HH (goal.relabel j) literalPath
  intro γ k Ω cert bound stay data
  let ren := k ∘ j
  have keep' (p : Formula α) (hp : p ∈ Γ) : p.relabel ren ∈ Ω := by
    simpa only [ren,formulaRelabelComposition] using stay _ (keep p hp)
  let C := c.relabel ren
  let T := t.relabel ren
  let A := src.relabel ren
  let Z := dst.relabel ren
  let left := addressTerm C T A
  let right := addressTerm C T Z
  have cv' := renameInto goodC ren Ω keep'
  have tv' := renameInto goodT ren Ω keep'
  simp only [unaryRename,sucRelabel,zRelabel] at cv' tv'
  have fold := andL data
  have certGraph := exact_OriginalAddressAtIntro cv tv (positive raw L) left cert right C T A Z
    (exact_OriginalLiteralAddressReport C T A) (exact_OriginalLiteralAddressReport C T Z) cv' tv'
    (by simpa only [positiveAt,args5,C,T,A,Z,cc,tt,X,Y,ren,Term.relabel_relabel] using fold)
  rw [exact_OriginalAddressAt] at certGraph
  have eq := renameInto (order.map symm) k Ω stay
  simp only [ID1Completion.InternalTagArithmeticSyntaxProof.eqnRelabel,addRelabel,sucRelabel,
    Term.relabel_relabel] at eq
  have result := use γ ren Ω (extra.relabel k) cert bound keep' eq
    (by rw [acceptsGraph]; exact certGraph)
    (by simpa only [sucRelabel,HH,ren,Term.relabel_relabel] using andL (andR data))
    (andR (andR data))
  simpa only [ren,formulaRelabelComposition] using result

#print axioms exact_OpenStatBoundedLowerCountdown

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBoundedCountdownProofV2
