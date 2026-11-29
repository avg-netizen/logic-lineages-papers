module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramSearchedTypingTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneApplicationResultProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramSearchedProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramWitnessRowCasesProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaAddressProof
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneLambdaInvariantSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralDirectPhysicalReportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramSearchedTypingProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalControlGraphSupportProof (programRename projectionValue)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionRecover)
open ID1Completion.InternalAcceptanceSupportProof (programCases compositionRecover)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (sucRelabel zRelabel)
open ID1Completion.InternalAccessibilityRules (carrier)
open ID1Completion.InternalAccessibilityRulesProof (edgeIntroduction)
open ID1Completion.SourcePresentation (sourceBody)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowComputabilityFormulaTargets (accepts)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalSparsePathEnvelopeTargets (hopCodeTerm)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open Paper16AccessibilityMilestoneBetaTargetProgramRootTargetsV2 (betaPayload)
open Paper16AccessibilityMilestoneBetaTargetProgramSearchedProofV2 (exact_BetaSearchCases)
open Paper16AccessibilityMilestoneBetaTargetProgramWitnessRowCasesProofV2 (exact_WitnessCheckCases)
open NumberedWindowInternalNeutralFactsTargets (D direct)
open NumberedWindowInternalProbeTargets (typedAt)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH)
open NumberedWindowInternalFreshProbeParsedEmitter (rawResult)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparseAddressPositiveOpenTargets (addressReport)
open NumberedWindowInternalLiteralInheritedApplicationProof (exact_OriginalApplicationAcceptedGraph)
open NumberedWindowInternalLiteralDirectPhysicalReportProof (exact_OpenDirectPhysicalReportCases)
open NumberedWindowInternalLiteralHopCarrier (rawWithTarget)
open NumberedWindowInternalCoordinateChecks (exact_CertificateRules)
open NumberedWindowInternalDirectTypedListTargets (jRaw)
open NumberedWindowInternalDirectCoreTargets (dCore)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowOriginalComputabilityFormulaTargets (formulaType)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow CarrierTypingCases)
open Paper16AccessibilityMilestoneTypedRowsTargetsV2 (windowApp windowHop JoinedAt)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (carrierOn)
open Paper16AccessibilityMilestoneLambdaInvariantSyntaxV2 (edgeRename')
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (carrierRename typedRename)
open Paper16AccessibilityMilestoneLambdaInvariantTargetsV2 (betaTarget)
open Paper16AccessibilityMilestoneBetaAddressProof
  (exact_OpenInstalledBetaDirectTypeField exact_OpenInstalledCarrierRequestedType)
open Paper16AccessibilityMilestoneApplicationResultProofV2 (exact_ApplicationResultTyped)
open Paper16AccessibilityMilestoneBetaTargetProgramSearchedTypingTargetsV1

attribute [local irreducible] programGraph

variable {S : Spine.Signature} {K : List Ty} {W : List ProbeTy}

private theorem conjRename {α β : Type} (P Q : Formula α) (j : α → β) :
    (P ⊓ Q).relabel j = P.relabel j ⊓ Q.relabel j := rfl

private theorem directFromGraph (A : InstalledWindow S K W) (c : Nat)
    {α : Type} {Γ : List (Formula α)} (t hd w : OTerm α)
    (checked : D A.presentation c Γ (programGraph (windowHop A) (suc z) ![t,hd,w])) :
    D A.presentation c Γ (direct A.presentation (windowHop A) c t w) := by
  have acceptsHop : D A.presentation c Γ (accepts (windowHop A) t hd w) := by
    unfold programGraph accepts at *
    exact checked
  have certified := (exact_CertificateRules A.scalar (jRaw A.scalar) (windowHop A)
    (dCore A.scalar A.path permutation) false c (sourceBody A.presentation c)
    α Γ t w hd).2 acceptsHop
  exact edgeIntroduction certified


theorem exact_SearchedBetaPhysical (A : InstalledWindow S K W) (C : Program 3) (s : Settings)
    (U : Program 2) (c : Nat) : SearchedPhysicalRows A C s U c := by
  intro α Γ x u y goal held finish
  let B := sourceBody A.presentation c
  let p := windowApp A
  let h := windowHop A
  let L := A.least
  apply exact_BetaSearchCases p h L C s U B α Γ x u y goal held
  intro β j Δ pool q keep _ _ witness
  apply exact_WitnessCheckCases p h L U B β Δ (x.relabel j) (u.relabel j) (y.relabel j) pool q
    (goal.relabel j) witness
  intro γ n Θ t after r stay appGraph hopGraph
  let m := n ∘ j
  have keepM (f : Formula α) (used : f ∈ Γ) : f.relabel m ∈ Θ := by
    simpa only [m,formulaRelabelComposition] using stay _ (keep f used)
  have app : D A.presentation c Θ (accepts p (x.relabel m) (u.relabel m) t) := by
    rw [exact_OriginalApplicationAcceptedGraph]
    simpa only [m,Term.relabel_relabel] using appGraph
  let hd := hopCodeTerm after (q.relabel n) (rootWitnessTerm betaPayload) r
  have hop : D A.presentation c Θ (programGraph h (suc z) ![t,hd,y.relabel m]) := by
    simpa only [hd,m,Term.relabel_relabel] using hopGraph
  have step := directFromGraph A c t hd (y.relabel m) hop
  have result := finish γ m Θ t (q.relabel n) r after keepM app step hop
  simpa only [m,formulaRelabelComposition] using result

private def sourceAsSpine : LogicLineages.OrdinalComparison.Source.Ty → Ty
  | .ground => .ground
  | .arrow σ τ => .arrow (sourceAsSpine σ) (sourceAsSpine τ)

private theorem sourceAsSpineCorrect (τ : LogicLineages.OrdinalComparison.Source.Ty) :
    formulaType (sourceAsSpine τ) = τ := by
  induction τ with
  | ground => rfl
  | arrow σ τ hσ hτ => simp only [sourceAsSpine, formulaType, hσ, hτ]

private theorem typeOfDirectTarget (A : InstalledWindow S K W) (c : Nat)
    (typing : CarrierTypingCases A c) (τ : Ty)
    {α : Type} {Γ : List (Formula α)} (t w : OTerm α)
    (typed : D A.presentation c Γ (typedAt (chosenH A.probes W) (formulaType τ) t))
    (held : D A.presentation c Γ (carrier A.presentation false c w))
    (step : D A.presentation c Γ (direct A.presentation (windowHop A) c t w)) :
    D A.presentation c Γ (typedAt (chosenH A.probes W) (formulaType τ) w) := by
  let R := rawWithTarget A.scalar A.contextGuard A.typeGuard A.raw A.least
  apply exact_OpenDirectPhysicalReportCases A.scalar A.contextGuard A.typeGuard R A.least c t w
    (typedAt (chosenH A.probes W) (formulaType τ) w) step
  intro β j Δ _ ctx ty _ after keep _ report _ _ _
  change D A.presentation c Δ (addressReport (w.relabel j) ctx ty after) at report
  change D A.presentation c Δ
    ((typedAt (chosenH A.probes W) (formulaType τ) w).relabel j)
  rw [typedRename]
  have typed₁ : D A.presentation c Δ (typedAt (chosenH A.probes W) (formulaType τ) (t.relabel j)) := by
    simpa only [typedRename] using renameInto typed j Δ keep
  have held₁ : D A.presentation c Δ (carrier A.presentation false c (w.relabel j)) := by
    simpa only [carrierRename] using renameInto held j Δ keep
  have step₁ : D A.presentation c Δ (direct A.presentation (windowHop A) c (t.relabel j) (w.relabel j)) := by
    simpa only [direct,edgeRename'] using
      renameInto step j Δ keep
  have coordinate := exact_OpenInstalledBetaDirectTypeField A c τ
    (t.relabel j) (w.relabel j) ctx ty after typed₁ step₁ report
  obtain ⟨r⟩ := report
  have raw : D A.presentation c Δ (programGraph rawResult ty ![w.relabel j]) :=
    ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight (Derivation.conjunctionRight r))⟩
  exact exact_OpenInstalledCarrierRequestedType A c typing τ (w.relabel j) ty held₁ raw coordinate

theorem exact_SearchedBetaTyped (A : InstalledWindow S K W) (L₀ C : Program 3) (s : Settings) (U : Program 2)
    (c : Nat) (typing : CarrierTypingCases A c) (joined : JoinedAt A L₀ U c) :
    SearchedTargetTyped A C s U c := by
  intro σ τ α Γ x u w _ typed _ held
  let T := typedAt (chosenH A.probes W) τ w
  have both : D A.presentation c Γ (carrierOn A c w ⊓ T) := by
    apply exact_SearchedBetaPhysical A C s U c α Γ x u w (carrierOn A c w ⊓ T) held
    intro β j Δ t _ _ _ keep app step _
    have source : D A.presentation c Δ
        (typedAt (chosenH A.probes W) (formulaType (.arrow (sourceAsSpine σ) (sourceAsSpine τ)))
          (x.relabel j)) := by
      simpa only [formulaType,sourceAsSpineCorrect,typedRename] using renameInto typed j Δ keep
    have result := exact_ApplicationResultTyped S K W A L₀ U c typing joined
      (sourceAsSpine σ) (sourceAsSpine τ) β Δ (x.relabel j) (u.relabel j) t source app
    have h := joined.arithmetic.directCarrier β Δ t (w.relabel j) step
    have q := typeOfDirectTarget A c typing (sourceAsSpine τ) t (w.relabel j) result h step
    obtain ⟨h⟩ := h
    obtain ⟨q⟩ := q
    simpa only [T,carrierOn,conjRename,carrierRename,typedRename,sourceAsSpineCorrect] using
      (show D A.presentation c Δ
        (carrier A.presentation false c (w.relabel j) ⊓
          typedAt (chosenH A.probes W) (formulaType (sourceAsSpine τ)) (w.relabel j)) from
        ⟨Derivation.conjunctionIntroduction h q⟩)
  obtain ⟨r⟩ := both
  exact ⟨⟨Derivation.conjunctionLeft r⟩,⟨Derivation.conjunctionRight r⟩⟩

#print axioms exact_SearchedBetaPhysical
#print axioms exact_SearchedBetaTyped

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramSearchedTypingProofV1
