module

import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackValidatedPushPrimitiveProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackValidatedPushPreviousProofV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackValidatedPushTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFrameInstanceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFrameProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverHeaderFieldsOpenProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseAddressPositiveOpenBindingProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseDecodeSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenBodyProof

/-! Open frame validation for frozen target SHA-256
`57de4ad15c26f08a07ae8723287c4f8d3c137b263d64e6e30d46abcbee052622`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackValidatedPushProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchIntro successorBranchIntro successorBranchElim)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionAccept conjunctionRecover)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalControlGraphSupportProof
  (compositionValue outputTransport projectionValue programRename valueUnique)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalLessThanSupportProof (oneConstantValue)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCoverHeaderFieldsOpenProof (exact_OpenCoverHeaderFields)
open NumberedWindowInternalCoverHeaderFieldsSelectorsProof (selectorCases)
open NumberedWindowInternalFreshProbeParsedEmitter (addressGood rawContext rawResult rawLeast)
open NumberedWindowInternalFreshProbeProof (optionGraphCases)
open NumberedWindowInternalSparseAddressPositiveOpenBindingProof (addressReportRename)
open NumberedWindowInternalSparseAddressPositiveOpenTargets (addressReport)
open NumberedWindowInternalSparseDecodeSyntaxProof (unaryInputsRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (quadInputsRename)
open NumberedWindowInternalSparsePathEnvelope (exactBody)
open NumberedWindowInternalSparsePathEnvelopeOpenBodyProof (readPackedBody)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (packedArity)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (makeUnary unaryRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackFrameInstanceProofV1 (exact_FrameInstanceBoundary)
open Paper16AccessibilityMilestoneStructuralStackFrameProofV2 (exact_FramePushZero exact_FramePushPositive exact_StackFrameReads)
open Paper16AccessibilityMilestoneStructuralStackFrameTargetsV1
  (frameOn framePush frameSource frameTerm previousSource suppliedContext)
open Paper16AccessibilityMilestoneStructuralStackValidatedPushTargetsV1

attribute [local irreducible] programGraph

private abbrev D (B : Positive (Fin 1)) {α : Type} (Γ : List (Formula α)) (f : Formula α) :=
  Nonempty (Derivation B Γ f)

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

open Paper16AccessibilityMilestoneStructuralStackValidatedPushPrimitiveProofV1 (opened wire knownContext zeroSource positiveSource movePush switchOld)
open Paper16AccessibilityMilestoneStructuralStackValidatedPushPreviousProofV1 (previousCases)

theorem exact_ValidatedPushCanonical : ValidatedPushCanonical := by
  intro scalar cv B α Γ ty u e s goal held zero positive
  let xs : Fin 4 → OTerm α := ![ty,u,e,s]
  have fields := opened scalar cv xs held
  obtain ⟨rawChecks⟩ := conjunctionRecover (frameOn addressGood 1) _ xs fields.raw
  have valid : G B Γ addressGood (suc z) ![u] :=
    (wire addressGood 1 (suc z) xs).mp ⟨Derivation.conjunctionLeft rawChecks⟩
  apply exact_OpenCoverHeaderFields 3 3 B α Γ u goal valid
  intro β j Δ values retain size report _
  rcases values with _ | ⟨dst,_ | ⟨ut,_ | ⟨raw,_ | ⟨last,rest⟩⟩⟩⟩ <;> simp at size
  let t := ty.relabel j
  let a := u.relabel j
  let v := e.relabel j
  let out := s.relabel j
  let tape : Fin 4 → OTerm β := ![t,a,v,out]
  have h := movePush scalar cv ty u e s j Δ retain held
  have good := renameInto valid j Δ retain
  simp only [unaryRename,sucRelabel,zRelabel] at good
  obtain ⟨context⟩ := (show G B Δ rawContext dst ![a] from report.1)
  obtain ⟨typeRun⟩ := (show G B Δ rawResult ut ![a] from report.2.1)
  obtain ⟨key⟩ := (show G B Δ rawLeast raw ![a] from report.2.2.1)
  obtain ⟨good⟩ := good
  have addr : D B Δ (addressReport a dst ut raw) := ⟨Derivation.conjunctionIntroduction good
    (Derivation.conjunctionIntroduction context (Derivation.conjunctionIntroduction typeRun key))⟩
  have frameCheck := (opened scalar cv tape h).form
  apply previousCases t a v out (goal.relabel j) frameCheck
  · intro γ k Ξ keep same
    let m := k ∘ j
    have both (f : Formula α) (hf : f ∈ Γ) : f.relabel m ∈ Ξ := by
      rw [← formulaRelabelComposition j k f]
      exact keep _ (retain f hf)
    have same' : D B Ξ (eqn (e.relabel m) z) := by simpa only [v,m,Term.relabel_relabel] using same
    let p := ty.relabel m
    let q := u.relabel m
    let r := s.relabel m
    let dst' := dst.relabel k
    let ut' := ut.relabel k
    let ys : Fin 4 → OTerm γ := ![p,q,z,r]
    have moved := movePush scalar cv ty u e s m Ξ both held
    have ready := opened scalar cv ys (switchOld (validatedPush scalar cv) p q _ z r same' moved)
    have ad := renameInto addr k Ξ keep
    simp only [addressReportRename,a,m,Term.relabel_relabel] at ad
    obtain ⟨ad'⟩ := ad
    let cRun := Derivation.conjunctionLeft (Derivation.conjunctionRight ad')
    let tRun := Derivation.conjunctionLeft (Derivation.conjunctionRight (Derivation.conjunctionRight ad'))
    obtain ⟨_,typed,result⟩ := (exact_FramePushZero B γ Ξ p q r dst' ut' ⟨cRun⟩ ⟨tRun⟩).mp ready.raw
    have cvRun := (knownContext cv dst' ys (zeroSource p q r dst' ⟨cRun⟩)).mp ready.ctx
    rw [formulaRelabelComposition j k goal]
    exact zero γ m Ξ dst' ut' (raw.relabel k) both ((wire scalar 1 (suc z) ys).mp ready.arg)
      cvRun ad typed same' result
  · intro γ k Ξ src oldTo bare keep same
    let m := k ∘ j
    have both (f : Formula α) (hf : f ∈ Γ) : f.relabel m ∈ Ξ := by
      rw [← formulaRelabelComposition j k f]
      exact keep _ (retain f hf)
    have same' : D B Ξ (eqn (e.relabel m) (frameTerm src oldTo bare)) := by
      simpa only [v,m,Term.relabel_relabel] using same
    let p := ty.relabel m
    let q := u.relabel m
    let r := s.relabel m
    let dst' := dst.relabel k
    let ut' := ut.relabel k
    let old := frameTerm src oldTo bare
    let ys : Fin 4 → OTerm γ := ![p,q,old,r]
    have moved := movePush scalar cv ty u e s m Ξ both held
    have ready := opened scalar cv ys (switchOld (validatedPush scalar cv) p q _ old r same' moved)
    have ad := renameInto addr k Ξ keep
    simp only [addressReportRename,a,m,Term.relabel_relabel] at ad
    obtain ⟨ad'⟩ := ad
    let cRun := Derivation.conjunctionLeft (Derivation.conjunctionRight ad')
    let tRun := Derivation.conjunctionLeft (Derivation.conjunctionRight (Derivation.conjunctionRight ad'))
    obtain ⟨_,typed,sameDst,result⟩ :=
      (exact_FramePushPositive B γ Ξ p q r dst' ut' src oldTo bare ⟨cRun⟩ ⟨tRun⟩).mp ready.raw
    have cvRun := (knownContext cv src ys (positiveSource p q r src oldTo bare)).mp ready.ctx
    rw [formulaRelabelComposition j k goal]
    exact positive γ m Ξ src dst' oldTo bare ut' (raw.relabel k) both ((wire scalar 1 (suc z) ys).mp ready.arg)
      cvRun ad typed sameDst same' result


#print axioms exact_ValidatedPushCanonical

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackValidatedPushProofV1
