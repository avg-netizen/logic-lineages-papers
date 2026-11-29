module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedBinderDiagonalTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedMatrixCasesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackLiveFrameAddressProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackSelectedBoundFusionProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportInstalledBinderFusionProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalCertifiedUnionProgressSupportProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedGrammarLambdaOwnTermPartProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

/-! Read the actual old frame and select the installed singleton diagonal.
Frozen target SHA-256 `bee25a67d390e3c5b33522271d00247482b997bda44ea8e71428cf672ddd6acb`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedBinderDiagonalProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z eqn sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalCoverSelectedGrammarLambdaOwnTermPartProof (lambdaRename)
open NumberedWindowInternalCertifiedUnionProgressSupportProof (keepsComp)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof (oneRename)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackFrameTargetsV1 (frameTerm)
open Paper16AccessibilityMilestoneStructuralStackMatrixBoundTargetsV2 (stackMatrixBound stackMatrixSeed)
open Paper16AccessibilityMilestoneStructuralStackLiveFrameAddressProofV1 (exact_LiveFrameAddress)
open Paper16AccessibilityMilestoneStructuralStackSelectedBoundFusionProofV1 (exact_SelectedBoundFusion)
open Paper16AccessibilityMilestoneStructuralStackAdmittedMatrixCasesProofV1 (exact_AdmittedMatrixInstanceCases)
open Paper16AccessibilityMilestoneBetaInstanceTransportInstalledBinderFusionProofV1 (exact_InstalledBinderFusion)
open Paper16AccessibilityMilestoneStructuralStackAdmittedBinderDiagonalTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem frameRename {β : Type} (src dst bare : OTerm α) (j : α → β) :
    (frameTerm src dst bare).relabel j = frameTerm (src.relabel j) (dst.relabel j) (bare.relabel j) := by
  simp only [frameTerm,rawConsRename,zRelabel]

private theorem leastAtRaw (L : Program 3) (ctx ty old new out : OTerm α)
    (same : Nonempty (Derivation B Γ (eqn old new)))
    (report : G B Γ L out ![ctx,ty,old]) :
    G B Γ L out ![ctx,ty,new] :=
  inputsTransport L out ![ctx,ty,old] ![ctx,ty,new] (fun i =>
    Fin.cases ⟨refl ctx⟩ (Fin.cases ⟨refl ty⟩ (Fin.cases same (fun k => Fin.elim0 k))) i) report

theorem exact_AdmittedBinderDiagonal : AdmittedBinderDiagonal := by
  intro s base T V₀ TV M cv L codes V Va H₀ H U i headers B α Γ src dst env binder
    body ty q r selected address pushedImage goal oldAddress newAddress actual argScalar pushed use
  apply exact_AdmittedMatrixInstanceCases i L H B α Γ src dst env ty q r
    (lambdaTerm binder body) selected goal oldAddress newAddress actual
  intro β j Δ lambdaImage keep checked oldMatrix least
  have atArg := renameInto argScalar j Δ keep
  simp only [programRename,oneRename,sucRelabel,zRelabel] at atArg
  apply exact_LiveFrameAddress s base T V TV M cv L codes B β Δ (address.relabel j)
    (goal.relabel j) atArg
  intro γ k Ξ arg stay picked valid
  let m := k ∘ j
  have intact := keepsComp Γ Δ Ξ j k keep stay
  have frame := renameInto checked k Ξ stay
  have old := renameInto oldMatrix k Ξ stay
  have before := renameInto least k Ξ stay
  have pushed' := renameInto pushed m Ξ intact
  simp only [programRename,oneRename,frameRename,sucRelabel,zRelabel,Term.relabel_relabel] at frame
  simp only [programRename,tripleInputsRename,lambdaRename,sucRelabel,zRelabel,Term.relabel_relabel]
    at old before
  simp only [programRename,tripleInputsRename,rawConsRename,sucRelabel,zRelabel] at pushed'
  let e := env.relabel m
  let d := binder.relabel m
  let b := body.relabel m
  let y := pushedImage.relabel m
  let pushedEnv := rawCons (rawCons d (address.relabel m)) e
  let F := stackMatrixBound H
  have policy := exact_SelectedBoundFusion s base T V₀ TV M cv L codes headers B γ Ξ
    (src.relabel m) (dst.relabel m) e d (address.relabel m) arg frame
    (by simpa only [m,Term.relabel_relabel] using picked) valid
  rw [formulaRelabelComposition]
  apply exact_InstalledBinderFusion Va H₀ F F headers B γ Ξ e arg pushedEnv d b
    (lambdaImage.relabel k) y (goal.relabel m) policy old pushed'
  intro δ l Ω child stay' shaped matrix resultAgrees
  let n := l ∘ m
  have all := keepsComp Γ Ξ Ω m l intact stay'
  have rawArg := renameInto picked l Ω stay'
  have readL := renameInto before l Ω stay'
  simp only [programRename,oneRename,Term.relabel_relabel] at rawArg
  simp only [programRename,tripleInputsRename,sucRelabel,Term.relabel_relabel] at readL
  have select := leastAtRaw L (dst.relabel n) (ty.relabel n) ((lambdaImage.relabel k).relabel l)
    (lambdaTerm (binder.relabel n) child) (suc (selected.relabel n))
    (by simpa only [d,n,Term.relabel_relabel] using shaped)
    (by simpa only [n,m,Term.relabel_relabel,Function.comp_assoc] using readL)
  rw [formulaRelabelComposition]
  apply use δ n Ω (arg.relabel l) child all
  · simpa only [n,m,Function.comp_assoc] using rawArg
  · simpa only [e,b,n,F,stackMatrixSeed,Term.relabel_relabel] using matrix
  · exact select
  · intro result ran
    simpa only [y,n,Term.relabel_relabel] using resultAgrees result ran

#print axioms exact_AdmittedBinderDiagonal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedBinderDiagonalProofV1
