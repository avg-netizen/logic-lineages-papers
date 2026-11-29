module

import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackValidatedPushPrimitiveProofV1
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

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackValidatedPushIntroductionProofV1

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

open Paper16AccessibilityMilestoneStructuralStackValidatedPushPrimitiveProofV1 (Checks wire knownContext zeroSource positiveSource)

private theorem checked (scalar cv : Program 1) (xs : Fin 4 → OTerm α)
    (held : Checks B Γ scalar cv xs) :
    G B Γ (validatedPush scalar cv) (suc z) xs :=
  conjunctionAccept framePush (conjunction (frameOn scalar 1) (conjunction previousFrameCheck (previousContextCheck cv)))
    xs held.raw (conjunctionAccept (frameOn scalar 1) (conjunction previousFrameCheck (previousContextCheck cv))
    xs held.arg (conjunctionAccept previousFrameCheck (previousContextCheck cv) xs held.form held.ctx))

theorem exact_ValidatedStackBoundary : ValidatedStackBoundary := by
  trace "validated-push: ValidatedStackBoundary"
  intro S K W A c seed head argument
  obtain ⟨f,b,i,e⟩ := exact_FrameInstanceBoundary S K W A c seed head argument
  exact ⟨f,b,i,e⟩

theorem exact_ValidatedPushZero : ValidatedPushZero := by
  trace "validated-push: ValidatedPushZero"
  intro scalar cv B α Γ ty u dst raw arg ctx addr
  let s := frameTerm (rawCons ty dst) dst (rawCons (rawCons ty u) z)
  let xs : Fin 4 → OTerm α := ![ty,u,z,s]
  obtain ⟨ad⟩ := addr
  let c := Derivation.conjunctionLeft (Derivation.conjunctionRight ad)
  let t := Derivation.conjunctionLeft (Derivation.conjunctionRight (Derivation.conjunctionRight ad))
  trace "validated-push: zero base"
  have base := (exact_FramePushZero B α Γ ty u s dst ty ⟨c⟩ ⟨t⟩).mpr
    ⟨⟨Derivation.conjunctionLeft ad⟩,⟨refl ty⟩,⟨refl s⟩⟩
  have syntaxReport : G B Γ previousFrameCheck (suc z) xs :=
    zeroBranchIntro (.projection 2) (constantOne 4) (frameOn (exactBody 3) 2)
      (suc z) xs (projectionValue 2 xs) (oneConstantValue xs)
  trace "validated-push: assemble checks"
  exact checked scalar cv xs ⟨base,(wire scalar 1 (suc z) xs).mpr arg,syntaxReport,
    (knownContext cv dst xs (zeroSource ty u s dst ⟨c⟩)).mpr ctx⟩

theorem exact_ValidatedPushPositive : ValidatedPushPositive := by
  trace "validated-push: ValidatedPushPositive"
  intro scalar cv B α Γ ty u src dst bare raw arg ctx addr
  let e := frameTerm src dst bare
  let s := frameTerm (rawCons ty src) dst (rawCons (rawCons ty u) bare)
  let xs : Fin 4 → OTerm α := ![ty,u,e,s]
  obtain ⟨ad⟩ := addr
  let c := Derivation.conjunctionLeft (Derivation.conjunctionRight ad)
  let t := Derivation.conjunctionLeft (Derivation.conjunctionRight (Derivation.conjunctionRight ad))
  trace "validated-push: positive base"
  have base := (exact_FramePushPositive B α Γ ty u s dst ty src dst bare ⟨c⟩ ⟨t⟩).mpr
    ⟨⟨Derivation.conjunctionLeft ad⟩,⟨refl ty⟩,⟨refl dst⟩,⟨refl s⟩⟩
  have shape : G B Γ (exactBody 3) (suc z) ![e] := packedArity [src,dst,bare]
  have syntaxReport : G B Γ previousFrameCheck (suc z) xs :=
    successorBranchIntro (.projection 2) (constantOne 4) (frameOn (exactBody 3) 2)
      (suc z) _ xs (projectionValue 2 xs) ((wire (exactBody 3) 2 (suc z) xs).mpr shape)
  trace "validated-push: assemble checks"
  exact checked scalar cv xs ⟨base,(wire scalar 1 (suc z) xs).mpr arg,syntaxReport,
    (knownContext cv src xs (positiveSource ty u s src dst bare)).mpr ctx⟩


#print axioms exact_ValidatedStackBoundary
#print axioms exact_ValidatedPushZero
#print axioms exact_ValidatedPushPositive

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackValidatedPushIntroductionProofV1
