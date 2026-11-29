module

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

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackValidatedPushPrimitiveProofV1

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

structure Checks (B : Positive (Fin 1)) (Γ : List (Formula α))
    (scalar cv : Program 1) (xs : Fin 4 → OTerm α) : Prop where
  raw : G B Γ framePush (suc z) xs
  arg : G B Γ (frameOn scalar 1) (suc z) xs
  form : G B Γ previousFrameCheck (suc z) xs
  ctx : G B Γ (previousContextCheck cv) (suc z) xs

theorem opened (scalar cv : Program 1) (xs : Fin 4 → OTerm α)
    (held : G B Γ (validatedPush scalar cv) (suc z) xs) :
    Checks B Γ scalar cv xs := by
  obtain ⟨outer⟩ := conjunctionRecover framePush
    (conjunction (frameOn scalar 1) (conjunction previousFrameCheck (previousContextCheck cv))) xs held
  obtain ⟨inner⟩ := conjunctionRecover (frameOn scalar 1)
    (conjunction previousFrameCheck (previousContextCheck cv)) xs ⟨Derivation.conjunctionRight outer⟩
  obtain ⟨previous⟩ := conjunctionRecover previousFrameCheck (previousContextCheck cv) xs
    ⟨Derivation.conjunctionRight inner⟩
  exact ⟨⟨Derivation.conjunctionLeft outer⟩,⟨Derivation.conjunctionLeft inner⟩,
    ⟨Derivation.conjunctionLeft previous⟩,⟨Derivation.conjunctionRight previous⟩⟩

theorem checked (scalar cv : Program 1) (xs : Fin 4 → OTerm α)
    (held : Checks B Γ scalar cv xs) :
    G B Γ (validatedPush scalar cv) (suc z) xs :=
  conjunctionAccept framePush _ xs held.raw (conjunctionAccept (frameOn scalar 1)
    _ xs held.arg (conjunctionAccept previousFrameCheck (previousContextCheck cv) xs held.form held.ctx))

theorem wire (p : Program 1) (i : Fin 4) (out : OTerm α) (xs : Fin 4 → OTerm α) :
    G B Γ (frameOn p i) out xs ↔ G B Γ p out ![xs i] := by
  have read : ∀ j : Fin 1, G B Γ (.projection i) ((![xs i] : Fin 1 → OTerm α) j) xs := by
    intro j
    obtain rfl := Fin.eq_zero j
    exact projectionValue i xs
  exact ⟨fun h => compositionRecover p _ out xs ![xs i] h read,
    fun h => compositionValue p _ out xs ![xs i] h read⟩

theorem knownContext (cv : Program 1) (old : OTerm α) (xs : Fin 4 → OTerm α)
    (before : G B Γ previousSource old xs) :
    G B Γ (previousContextCheck cv) (suc z) xs ↔ G B Γ cv (suc z) ![old] := by
  have read : ∀ j : Fin 1, G B Γ previousSource ((![old] : Fin 1 → OTerm α) j) xs := by
    intro j
    obtain rfl := Fin.eq_zero j
    exact before
  exact ⟨fun h => compositionRecover cv _ (suc z) xs ![old] h read,
    fun h => compositionValue cv _ (suc z) xs ![old] h read⟩

theorem zeroSource (ty u s dst : OTerm α)
    (ctx : G B Γ rawContext dst ![u]) :
    G B Γ previousSource dst ![ty,u,z,s] :=
  zeroBranchIntro (.projection 2) suppliedContext (frameOn frameSource 2) dst ![ty,u,z,s]
    (projectionValue 2 _) ((wire rawContext 1 dst ![ty,u,z,s]).mpr ctx)

theorem positiveSource (ty u s src dst bare : OTerm α) :
    G B Γ previousSource src ![ty,u,frameTerm src dst bare,s] := by
  let e := frameTerm src dst bare
  let xs : Fin 4 → OTerm α := ![ty,u,e,s]
  exact successorBranchIntro (.projection 2) suppliedContext (frameOn frameSource 2) src _ xs
    (projectionValue 2 xs) ((wire frameSource 2 src xs).mpr (exact_StackFrameReads B α Γ src dst bare).1)

theorem movePush {β : Type} (scalar cv : Program 1) (ty u e s : OTerm α)
    (j : α → β) (Δ : List (Formula β)) (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ)
    (held : G B Γ (validatedPush scalar cv) (suc z) ![ty,u,e,s]) :
    G B Δ (validatedPush scalar cv) (suc z) ![ty.relabel j,u.relabel j,e.relabel j,s.relabel j] := by
  simpa only [programRename,quadInputsRename,sucRelabel,zRelabel] using renameInto held j Δ keep

theorem switchOld (p : Program 4) (ty u e old s : OTerm α)
    (same : D B Γ (eqn e old)) (held : G B Γ p (suc z) ![ty,u,e,s]) :
    G B Γ p (suc z) ![ty,u,old,s] := by
  apply inputsTransport p (suc z) ![ty,u,e,s] ![ty,u,old,s] _ held
  intro i
  exact Fin.cases (show D B Γ (eqn ty ty) from ⟨refl ty⟩)
    (Fin.cases (show D B Γ (eqn u u) from ⟨refl u⟩)
      (Fin.cases same (Fin.cases (show D B Γ (eqn s s) from ⟨refl s⟩) (fun k => Fin.elim0 k)))) i

theorem exact_ValidatedStackBoundary : ValidatedStackBoundary := by
  intro S K W A c seed head argument
  obtain ⟨f,b,i,e⟩ := exact_FrameInstanceBoundary S K W A c seed head argument
  exact ⟨f,b,i,e⟩

theorem exact_ValidatedPushZero : ValidatedPushZero := by
  intro scalar cv B α Γ ty u dst raw arg ctx addr
  let s := frameTerm (rawCons ty dst) dst (rawCons (rawCons ty u) z)
  let xs : Fin 4 → OTerm α := ![ty,u,z,s]
  obtain ⟨ad⟩ := addr
  let c := Derivation.conjunctionLeft (Derivation.conjunctionRight ad)
  let t := Derivation.conjunctionLeft (Derivation.conjunctionRight (Derivation.conjunctionRight ad))
  have base := (exact_FramePushZero B α Γ ty u s dst ty ⟨c⟩ ⟨t⟩).mpr
    ⟨⟨Derivation.conjunctionLeft ad⟩,⟨refl ty⟩,⟨refl s⟩⟩
  have syntaxReport : G B Γ previousFrameCheck (suc z) xs :=
    zeroBranchIntro (.projection 2) (constantOne 4) (frameOn (exactBody 3) 2)
      (suc z) xs (projectionValue 2 xs) (oneConstantValue xs)
  exact checked scalar cv xs ⟨base,(wire scalar 1 (suc z) xs).mpr arg,syntaxReport,
    (knownContext cv dst xs (zeroSource ty u s dst ⟨c⟩)).mpr ctx⟩

theorem exact_ValidatedPushPositive : ValidatedPushPositive := by
  intro scalar cv B α Γ ty u src dst bare raw arg ctx addr
  let e := frameTerm src dst bare
  let s := frameTerm (rawCons ty src) dst (rawCons (rawCons ty u) bare)
  let xs : Fin 4 → OTerm α := ![ty,u,e,s]
  obtain ⟨ad⟩ := addr
  let c := Derivation.conjunctionLeft (Derivation.conjunctionRight ad)
  let t := Derivation.conjunctionLeft (Derivation.conjunctionRight (Derivation.conjunctionRight ad))
  have base := (exact_FramePushPositive B α Γ ty u s dst ty src dst bare ⟨c⟩ ⟨t⟩).mpr
    ⟨⟨Derivation.conjunctionLeft ad⟩,⟨refl ty⟩,⟨refl dst⟩,⟨refl s⟩⟩
  have shape : G B Γ (exactBody 3) (suc z) ![e] := packedArity [src,dst,bare]
  have syntaxReport : G B Γ previousFrameCheck (suc z) xs :=
    successorBranchIntro (.projection 2) (constantOne 4) (frameOn (exactBody 3) 2)
      (suc z) _ xs (projectionValue 2 xs) ((wire (exactBody 3) 2 (suc z) xs).mpr shape)
  exact checked scalar cv xs ⟨base,(wire scalar 1 (suc z) xs).mpr arg,syntaxReport,
    (knownContext cv src xs (positiveSource ty u s src dst bare)).mpr ctx⟩


#print axioms exact_ValidatedStackBoundary
#print axioms exact_ValidatedPushZero
#print axioms exact_ValidatedPushPositive

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackValidatedPushPrimitiveProofV1
