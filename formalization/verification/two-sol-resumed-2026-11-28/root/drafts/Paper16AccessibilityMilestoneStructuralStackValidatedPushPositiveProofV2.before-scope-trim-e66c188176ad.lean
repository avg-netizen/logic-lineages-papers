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

import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackValidatedPushCheckedProofV1

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackValidatedPushPositiveProofV2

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

open Paper16AccessibilityMilestoneStructuralStackValidatedPushCheckedProofV1 (exact_CheckedPushAssembly)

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
  exact exact_CheckedPushAssembly scalar cv B α Γ xs ⟨base,(wire scalar 1 (suc z) xs).mpr arg,syntaxReport,
    (knownContext cv src xs (positiveSource ty u s src dst bare)).mpr ctx⟩

#print axioms exact_ValidatedPushPositive

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackValidatedPushPositiveProofV2
