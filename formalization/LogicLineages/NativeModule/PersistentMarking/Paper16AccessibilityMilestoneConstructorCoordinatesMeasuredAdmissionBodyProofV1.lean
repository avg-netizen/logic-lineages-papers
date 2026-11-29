module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasuredAdmissionTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasuredAdmissionHeadsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasureApplicationsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasureGrammarProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasureLeavesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasuredAdmissionGuardsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasuredAdmissionBindingProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasuredAdmissionExistentialProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmissionShapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmissionOpenProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeKeyChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedGrammarLambdaOwnTermPartProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseApplicationOutputCoreReportSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverMeasuredDispatchRenameProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalOrderProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasuredAdmissionBodyProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalAdditionLawsProof (add)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalOriginalOrderProof (orderCases actualOriginalOrderIntroduction)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF orderRename addRelabel)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc eqn eqnRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (symm trans)
open ID1Completion.InternalSourceInversionSupportProof (onEquality)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalAuxExchangeKeyChecks (exact_OpenRawConsBounds)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalCoverSelectedGrammarLambdaOwnTermPartProof (lambdaRename)
open NumberedWindowInternalCoverMeasuredDispatchRenameProof (keepThrough)
open NumberedWindowInternalFactoredAuxOwnCoverTargets (typesTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSettingsGrammarGuardNumericTargets (GrammarTypeInclusion)
open NumberedWindowInternalSparseApplicationOutputCoreReportSyntaxProof (auxiliaryRename)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (moveReport rawConsRename inputsRename)
open NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof (graphRename)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureApplicationsProofV1
  (exact_OpenLambdaGrammar exact_OpenAuxiliaryGrammar)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureGrammarProofV1
  (exact_OpenArgsConsGrammar measuredTermRename)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureLeavesProofV1 (exact_OpenEmptyArgsGrammar)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasuredAdmissionBindingProofV1
  (measuredExistsRename measuredBelowRename)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasuredAdmissionExistentialProofV1
  (introduceMeasuredTerm introduceMeasuredArgs consumeMeasuredTerm consumeMeasuredArgs transportMeasured)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasuredAdmissionGuardsProofV1
  (grammarType earlierTerm earlierArgs)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasuredAdmissionHeadsProofV1
  (admittedType admittedHead admittedArrow)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasuredAdmissionTargetsV1
open Paper16AccessibilityMilestoneRawDepthChildProofV1 (exact_PackedRawFieldBound)
open Paper16AccessibilityMilestoneStructuralStackAdmissionOpenProofV1 (exact_GuardLambda exact_GuardApplication)
open Paper16AccessibilityMilestoneStructuralStackAdmissionOpenTargetsV1 (valid)
open Paper16AccessibilityMilestoneStructuralStackAdmissionShapeProofV1 (exact_GuardArgumentCases)
open Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3
  (structuralAdmission structuralArgsAdmission)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andL andR hyp)

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

theorem measuredLambda (F : Program 1) (s : Settings) (Ann TV HV : Program 1)
    (dom body : OTerm α) (included : GrammarTypeInclusion s)
    (earlier : D B Γ (measuredBelow F s (structuralAdmission s Ann TV HV)
      (structuralArgsAdmission s Ann TV HV) (lambdaTerm dom body)))
    (accepted : D B Γ (valid (structuralAdmission s Ann TV HV) (lambdaTerm dom body))) :
    D B Γ (measuredExists F s true (lambdaTerm dom body)) := by
  let T := structuralAdmission s Ann TV HV
  let A := structuralArgsAdmission s Ann TV HV
  let raw := lambdaTerm dom body
  apply programCases Ann ![body] (measuredExists F s true raw)
  intro β j Δ cod keep ann
  rw [inputsRename] at ann
  simp only [measuredExistsRename,raw,lambdaRename]
  let d := dom.relabel j
  let q := body.relabel j
  have held := moveReport j Δ keep T (suc z) raw accepted
  simp only [zRelabel,ID1Completion.InternalTagArithmeticSyntaxProof.sucRelabel,raw,lambdaRename] at held
  have children := (exact_GuardLambda Ann (admittedType s TV) (admittedHead s HV) (admittedArrow s)
    B β Δ d q cod ann).mp held
  have membership := grammarType s TV d included (andL children)
  have earlier' := renameInto earlier j Δ keep
  simp only [measuredBelowRename,lambdaRename] at earlier'
  have smaller := exact_PackedRawFieldBound B β Δ (numeral 2) [d,q] q (by simp)
  have paid := earlierTerm F s T A (lambdaTerm d q) q smaller earlier' (andR (andR children))
  apply consumeMeasuredTerm F s q (measuredExists F s true (lambdaTerm d q)) paid
  intro γ k Ξ m dep w state terms args stay measured
  simp only [measuredExistsRename,lambdaRename]
  have domain := renameInto membership k Ξ stay
  simp only [graphRename,typesTerm,numeralRename] at domain
  apply exact_OpenLambdaGrammar F s B γ Ξ (d.relabel k) (q.relabel k)
    m dep w state terms args _ domain measured
  intro δ l Ω out depth width st ts ars _ placed
  simp only [measuredExistsRename,lambdaRename]
  exact introduceMeasuredTerm F s _ out depth width st ts ars placed

theorem measuredAux (F : Program 1) (s : Settings) (Ann TV HV : Program 1)
    (dom cod fn arg : OTerm α) (included : GrammarTypeInclusion s)
    (earlier : D B Γ (measuredBelow F s (structuralAdmission s Ann TV HV)
      (structuralArgsAdmission s Ann TV HV) (auxiliaryTerm dom cod fn arg)))
    (accepted : D B Γ (valid (structuralAdmission s Ann TV HV) (auxiliaryTerm dom cod fn arg))) :
    D B Γ (measuredExists F s true (auxiliaryTerm dom cod fn arg)) := by
  let T := structuralAdmission s Ann TV HV
  let A := structuralArgsAdmission s Ann TV HV
  let raw := auxiliaryTerm dom cod fn arg
  have children := (exact_GuardApplication Ann (admittedType s TV) (admittedHead s HV) (admittedArrow s)
    B α Γ dom cod fn arg).mp accepted
  have memberDom := grammarType s TV dom included (andL children)
  have memberCod := grammarType s TV cod included (andL (andR children))
  have lowF := exact_PackedRawFieldBound B α Γ (numeral 6) [dom,cod,fn,arg] fn (by simp)
  have lowA := exact_PackedRawFieldBound B α Γ (numeral 6) [dom,cod,fn,arg] arg (by simp)
  have f := earlierTerm F s T A raw fn lowF earlier (andL (andR (andR children)))
  have a := earlierTerm F s T A raw arg lowA earlier (andR (andR (andR children)))
  apply consumeMeasuredTerm F s fn (measuredExists F s true raw) f
  intro β j Δ mf df wf fs ft fa keep left
  simp only [measuredExistsRename,raw,auxiliaryRename]
  have retained := renameInto a j Δ keep
  rw [measuredExistsRename] at retained
  apply consumeMeasuredTerm F s (arg.relabel j) _ retained
  intro γ n Ξ ma da wa sa ta aa retain right
  simp only [measuredExistsRename,auxiliaryRename,Term.relabel_relabel]
  let map := n ∘ j
  have all := keepThrough j n keep retain
  have dom' := renameInto memberDom map Ξ all
  have cod' := renameInto memberCod map Ξ all
  simp only [graphRename,typesTerm,numeralRename] at dom' cod'
  have mf' := measuredTermRename F s (fn.relabel j) mf df wf fs ft fa n Ξ retain left
  simp only [Term.relabel_relabel] at mf' right
  apply exact_OpenAuxiliaryGrammar F s B γ Ξ (dom.relabel map) (cod.relabel map)
    (fn.relabel map) (arg.relabel map) (mf.relabel n) (df.relabel n) (wf.relabel n)
    (fs.relabel n) (ft.relabel n) (fa.relabel n) ma da wa sa ta aa _ dom' cod' mf' right
  intro δ k Ω out depth width state terms args _ placed
  simp only [measuredExistsRename,auxiliaryRename]
  exact introduceMeasuredTerm F s _ out depth width state terms args placed

private theorem reindexBound (child raw other : OTerm α)
    (equal : D B Γ (eqn raw other)) (smaller : D B Γ (ltF child raw)) :
    D B Γ (ltF child other) := by
  apply orderCases Γ child raw (ltF child other) smaller
  intro β j Δ gap keep point
  rw [orderRename]
  have chosen := renameInto equal j Δ keep
  rw [eqnRelabel] at chosen
  obtain ⟨less⟩ := point
  obtain ⟨same⟩ := chosen
  apply actualOriginalOrderIntroduction B β Δ (child.relabel j) (other.relabel j) gap
  rw [onEquality]
  exact ⟨trans less same⟩

theorem measuredArgs (F : Program 1) (s : Settings) (Ann TV HV : Program 1) (raw : OTerm α)
    (earlier : D B Γ (measuredBelow F s (structuralAdmission s Ann TV HV)
      (structuralArgsAdmission s Ann TV HV) raw))
    (accepted : D B Γ (valid (structuralArgsAdmission s Ann TV HV) raw)) :
    D B Γ (measuredExists F s false raw) := by
  let T := structuralAdmission s Ann TV HV
  let A := structuralArgsAdmission s Ann TV HV
  let goal := measuredExists F s false raw
  apply exact_GuardArgumentCases Ann (admittedType s TV) (admittedHead s HV) (admittedArrow s)
    B α Γ raw goal accepted
  · let Δ := eqn raw z :: Γ
    have eq : D B Δ (eqn raw z) := hyp
    have empty : D B Δ (measuredExists F s false (z : OTerm α)) := by
      apply exact_OpenEmptyArgsGrammar F s B α Δ _
      intro β j Ξ state terms args keep reports
      simp only [measuredExistsRename,zRelabel]
      exact introduceMeasuredArgs F s _ _ _ _ state terms args reports
    exact transportMeasured F s false z raw (eq.map symm) empty
  · intro β j Δ h t keep rawShape children
    let x := raw.relabel j
    let full := rawCons h t
    let target := measuredExists F s false full
    rw [measuredExistsRename]
    have prior := renameInto earlier j Δ keep
    rw [measuredBelowRename] at prior
    obtain ⟨hl,tl⟩ := exact_OpenRawConsBounds B β Δ h t
    have paidH := earlierTerm F s T A x h (reindexBound h full x (rawShape.map symm) hl) prior (andL children)
    have paidT := earlierArgs F s T A x t (reindexBound t full x (rawShape.map symm) tl) prior (andR children)
    have joined : D B Δ target := by
      apply consumeMeasuredTerm F s h target paidH
      intro γ k Ξ mh dh wh hs hts has retain left
      simp only [target,full,measuredExistsRename,rawConsRename]
      have tail := renameInto paidT k Ξ retain
      rw [measuredExistsRename] at tail
      apply consumeMeasuredArgs F s (t.relabel k) _ tail
      intro δ l Ω mt dt wt ts tts tas stay right
      simp only [measuredExistsRename,rawConsRename,Term.relabel_relabel]
      let map := l ∘ k
      have head := measuredTermRename F s (h.relabel k) mh dh wh hs hts has l Ω stay left
      simp only [Term.relabel_relabel] at head right
      apply exact_OpenArgsConsGrammar F s B δ Ω (h.relabel map) (t.relabel map)
        (mh.relabel l) (dh.relabel l) (wh.relabel l) (hs.relabel l) (hts.relabel l)
        (has.relabel l) mt dt wt ts tts tas _ head right
      intro ε m Λ out depth width state terms args _ placed
      simp only [measuredExistsRename,rawConsRename]
      exact introduceMeasuredArgs F s _ out depth width state terms args placed
    exact transportMeasured F s false full x (rawShape.map symm) joined

#print axioms measuredLambda
#print axioms measuredAux
#print axioms measuredArgs

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasuredAdmissionBodyProofV1
