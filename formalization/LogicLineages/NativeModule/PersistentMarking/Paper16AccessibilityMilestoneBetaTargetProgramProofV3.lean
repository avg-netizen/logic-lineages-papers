module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramTargetsV3
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneApplicationResultProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaAddressProof
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneLambdaInvariantSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralDirectPhysicalReportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramProofV3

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
open Paper16AccessibilityMilestoneBetaTargetProgramTargetsV3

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

theorem exact_BetaTargetPhysical (A : InstalledWindow S K W) (U : Program 2) (c : Nat) :
    PhysicalRows A U c := by
  intro α Γ x u w goal held use
  let p := windowApp A
  let h := windowHop A
  let L := A.least
  let B := sourceBody A.presentation c
  let xs : Fin 3 → OTerm α := ![x,u,w]
  apply programCases (Gamma := Γ) (applicationAddress L) xs goal
  intro β j Δ t keep picked
  let x₁ := x.relabel j
  let u₁ := u.relabel j
  let w₁ := w.relabel j
  let ys : Fin 3 → OTerm β := ![x₁,u₁,w₁]
  have picked₁ : Nonempty (Derivation B Δ (programGraph (applicationAddress L) t ys)) := by
    simpa only [xs,ys,x₁,u₁,w₁,tripleInputsRename] using picked
  have moved := renameInto held j Δ keep
  simp only [betaTarget,programRename,tripleInputsRename,sucRelabel,zRelabel] at moved
  obtain ⟨runs⟩ := conjunctionRecover (applicationCheck p L) (hopCheck h L U) ys moved
  have runApp : Nonempty (Derivation B Δ (programGraph p (suc z) ![x₁,u₁,t])) := by
    apply compositionRecover p ![.projection 0,.projection 1,applicationAddress L]
      (suc z) ys ![x₁,u₁,t] ⟨Derivation.conjunctionLeft runs⟩
    intro i
    exact Fin.cases (projectionValue 0 ys) (Fin.cases (projectionValue 1 ys)
      (Fin.cases picked₁ (fun q => Fin.elim0 q))) i
  have runHop : Nonempty (Derivation B Δ (programGraph (hopCheck h L U) (suc z) ys)) :=
    ⟨Derivation.conjunctionRight runs⟩
  apply programCases (Gamma := Δ) (betaCertificate U) ys (goal.relabel j)
  intro γ n Θ hd stay checked
  let m := n ∘ j
  let zs : Fin 3 → OTerm γ := ![x₁.relabel n,u₁.relabel n,w₁.relabel n]
  have keepM (f : Formula α) (hf : f ∈ Γ) : f.relabel m ∈ Θ := by
    simpa only [m,formulaRelabelComposition] using stay _ (keep f hf)
  have cert : Nonempty (Derivation B Θ (programGraph (betaCertificate U) hd zs)) := by
    simpa only [ys,zs,tripleInputsRename] using checked
  have addr₁ : Nonempty (Derivation B Θ (programGraph (applicationAddress L) (t.relabel n) zs)) := by
    simpa only [ys,zs,programRename,tripleInputsRename] using renameInto picked₁ n Θ stay
  have hop₁ : Nonempty (Derivation B Θ (programGraph (hopCheck h L U) (suc z) zs)) := by
    simpa only [ys,zs,programRename,tripleInputsRename,sucRelabel,zRelabel] using
      renameInto runHop n Θ stay
  have hopGraph : Nonempty
      (Derivation B Θ (programGraph h (suc z) ![t.relabel n,hd,w₁.relabel n])) := by
    apply compositionRecover h ![applicationAddress L,betaCertificate U,.projection 2]
      (suc z) zs ![t.relabel n,hd,w₁.relabel n] hop₁
    intro i
    exact Fin.cases addr₁ (Fin.cases cert (Fin.cases (projectionValue 2 zs)
      (fun q => Fin.elim0 q))) i
  have app : D A.presentation c Θ
      (accepts p (x.relabel m) (u.relabel m) (t.relabel n)) := by
    rw [exact_OriginalApplicationAcceptedGraph]
    simpa only [programRename,tripleInputsRename,sucRelabel,zRelabel,x₁,u₁,m,
      Term.relabel_relabel] using renameInto runApp n Θ stay
  have step := directFromGraph A c (t.relabel n) hd (w₁.relabel n) hopGraph
  have done := use γ m Θ (t.relabel n) keepM app
    (by simpa only [w₁,m,Term.relabel_relabel] using step)
  simpa only [m,formulaRelabelComposition] using done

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

theorem exact_BetaTargetTyped (A : InstalledWindow S K W) (L₀ : Program 3) (U : Program 2)
    (c : Nat) (typing : CarrierTypingCases A c) (joined : JoinedAt A L₀ U c) :
    TargetTyped A U c := by
  intro σ τ α Γ x u w _ typed _ held
  let T := typedAt (chosenH A.probes W) τ w
  have both : D A.presentation c Γ (carrierOn A c w ⊓ T) := by
    apply exact_BetaTargetPhysical A U c α Γ x u w (carrierOn A c w ⊓ T) held
    intro β j Δ t keep app step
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

#print axioms exact_BetaTargetPhysical
#print axioms exact_BetaTargetTyped

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramProofV3
