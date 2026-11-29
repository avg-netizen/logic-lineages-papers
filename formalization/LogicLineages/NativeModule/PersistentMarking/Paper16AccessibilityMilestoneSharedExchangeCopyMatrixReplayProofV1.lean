module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeCopyMatrixReplayTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeCopyMatrixImagesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentCopyTypedProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.GuardedSourceSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLambdaPrefixScopeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSyntaxMemoWindowSoundProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenNodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawRunRootTapeProof

/-! Frozen target SHA-256 `6f0927b7879fd9295e3a1f7c77929fb8d24f944a45bfae5053ff8ea2f27c16f2`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeCopyMatrixReplayProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open ID1Completion.InternalControlGraphSupportProof (programRename compositionValue projectionValue)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z eqn sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowAnnotationAlgorithm (declaration)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalAuxWindowOpenTargets (windowGraph)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalLiteralLambdaPrefixScopeProof (fiveInputsRename)
open NumberedWindowInternalLiteralRootDispatchNumericProof (guard)
open NumberedWindowInternalLiteralRootDispatchOpenProof (bit)
open NumberedWindowInternalLiteralSyntaxMemoWindowSoundProof (windowRename windowRawTransport)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelope (nodeGood)
open NumberedWindowInternalSparsePathEnvelopeOpenNodeProof (packedNode)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename rawConsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseRawRunRootTapeProof (rootReports)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawInstallationTargetsV1 (typedStrictDualRaw)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput markInput)
open Paper16AccessibilityMilestoneSharedExchangeCopyMatrixImagesProofV1 (exact_OpenCopyMatrixImages)
open Paper16AccessibilityMilestoneSharedExchangeCopyMatrixReplayTargetsV1
open Paper16AccessibilityMilestoneSharedExchangeTransparentCopyTargetsV1 (copyOwnerListTerm copyPayload)
open Paper16AccessibilityMilestoneSharedExchangeTransparentCopyTypedProofV1 (exact_OpenTransparentCopyTypedRaw)
open Paper16AccessibilityMilestoneSharedExchangeTransparentLabelTargetsV1 (LabelEndpointReports)
open Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3 (literalMember)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1 (exchangeImageUnaryTape)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)
open SourceComputabilityFormulaSupportProof (numeral)

attribute [local irreducible] programGraph typedStrictDualRaw
variable {B : Positive (Fin 1)} {α β : Type} {Γ : List (Formula α)}

private theorem witnessRename (j : α → β) :
    (rootWitnessTerm (copyPayload : OTerm α)).relabel j = (rootWitnessTerm copyPayload : OTerm β) := by
  simp only [rootWitnessTerm,copyPayload,rawConsRename,numeralRename,zRelabel]

private theorem physicalGuard (q r : OTerm α) : D B Γ (bit (guard 3 0) ![q,copyPayload,r]) := by
  let xs : Fin 3 → OTerm α := ![q,copyPayload,r]
  have payload : D B Γ (unary (nodeGood (literal 1 3) 0) (suc z) (copyPayload : OTerm α)) :=
    (packedNode (literal 1 3) (numeral 3) [] (literalGraph 3 ![copyPayload])).1
  apply compositionValue (nodeGood (literal 1 3) 0) ![.projection 1] (suc z) xs ![copyPayload] payload
  intro i
  obtain rfl := Fin.eq_zero i
  exact projectionValue 1 xs

private theorem moveEnds (V : Program 1) (covered strict : Program 3) (ctx ty left right : OTerm α)
    (p q : OTerm β) (j : α → β) (Δ : List (Formula β)) (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ)
    (same₁ : D B Δ (eqn (left.relabel j) p)) (same₂ : D B Δ (eqn (right.relabel j) q))
    (seen : LabelEndpointReports B Γ V covered strict ctx ty left right) :
    LabelEndpointReports B Δ V covered strict (ctx.relabel j) (ty.relabel j) p q := by
  have synt (old : OTerm α) (new : OTerm β) (eq : D B Δ (eqn (old.relabel j) new))
      (h : D B Γ (unary V (suc z) old)) : D B Δ (unary V (suc z) new) :=
    exchangeImageUnaryTape V (old.relabel j) new (suc z) eq
      (by simpa only [unaryRename,sucRelabel,zRelabel] using renameInto h j Δ keep)
  have win (W : Program 3) (old : OTerm α) (new : OTerm β) (eq : D B Δ (eqn (old.relabel j) new))
      (h : D B Γ (windowAt W ctx ty old)) : D B Δ (windowAt W (ctx.relabel j) (ty.relabel j) new) := by
    change D B Γ (windowGraph W ctx ty old) at h
    exact windowRawTransport W (ctx.relabel j) (ty.relabel j) (old.relabel j) new eq
      (by simpa only [windowRename] using renameInto h j Δ keep)
  exact ⟨synt left p same₁ seen.sourceSyntax,synt right q same₂ seen.targetSyntax,
    win covered left p same₁ seen.sourceCovered,win covered right q same₂ seen.targetCovered,
    win strict left p same₁ seen.sourceStrict,win strict right q same₂ seen.targetStrict⟩

private theorem retape (P : Program 5) (ctx ty p q w left right : OTerm α)
    (same₁ : D B Γ (eqn left p)) (same₂ : D B Γ (eqn right q))
    (step : G B Γ P (suc z) ![ctx,ty,p,w,q]) :
    G B Γ P (suc z) ![ctx,ty,left,w,right] :=
  inputsTransport P (suc z) ![ctx,ty,p,w,q] ![ctx,ty,left,w,right]
    (fun i => Fin.cases ⟨refl ctx⟩ (Fin.cases ⟨refl ty⟩ (Fin.cases (same₁.map symm)
      (Fin.cases ⟨refl w⟩ (Fin.cases (same₂.map symm) (fun k => Fin.elim0 k))))) i) step

theorem exact_OpenCopyMatrixWrappedRaw : OpenCopyMatrixWrappedRaw := by
  intro S K C s Ann V rawT T U rawBase base origin leaves wrapped covered strict leaf raw installed attach
    M f g B α Γ input depth ctx ty k bs es left right q r chosen member src dst ends
  let nf : OTerm α := numeral f
  let ng : OTerm α := numeral g
  let result : OTerm α := numeral (declaration g).1
  let ds := (declaration g).2
  let w : OTerm α := rootWitnessTerm copyPayload
  let goal := programGraph wrapped (suc z) ![ctx,ty,left,w,right]
  apply exact_OpenCopyMatrixImages M B α Γ input depth nf result k bs es left right ng ds goal src dst
  intro δ j Δ bs' es' keep _ _ same₁ same₂
  simp only [nf,ng,result,numeralRename] at same₁ same₂
  let c := ctx.relabel j
  let t := ty.relabel j
  let stamp := k.relabel j
  let first : OTerm δ := numeral f
  let next : OTerm δ := numeral g
  let p := labelOutput first (numeral (declaration g).1) (suc stamp) bs' es'
  let q := markInput next (copyOwnerListTerm first stamp bs' es' ds)
  let cert : OTerm δ := rootWitnessTerm copyPayload
  have sourceMember : D B Δ (unary (literalMember (fixed S K).window.2) (suc z) first) := by
    simpa only [first,unaryRename,sucRelabel,zRelabel,numeralRename] using renameInto member j Δ keep
  have current := moveEnds V covered strict ctx ty left right p q j Δ keep same₁ same₂ ends
  have step : G B Δ raw (suc z) ![c,t,p,cert,q] :=
    exact_OpenTransparentCopyTypedRaw S K C s Ann V rawT T U rawBase base origin leaves installed
      f g B δ Δ c t stamp bs' es' chosen sourceMember current
  have final := attach B δ Δ c t p cert q copyPayload step ⟨refl _⟩
    (rootReports p copyPayload q).2 ⟨refl _⟩ (physicalGuard p q)
  simp only [goal,w,programRename,fiveInputsRename,sucRelabel,zRelabel,witnessRename]
  exact retape wrapped c t p q cert (left.relabel j) (right.relabel j) same₁ same₂ final

#print axioms exact_OpenCopyMatrixWrappedRaw

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeCopyMatrixReplayProofV1
