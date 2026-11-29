module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackValidatedPushTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackValidatedPushCheckedProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackValidatedPushPrimitiveProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFrameProofV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenCellProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackValidatedPushZeroProofV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchIntro successorBranchIntro)
open ID1Completion.InternalControlGraphSupportProof (projectionValue)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalLessThanSupportProof (oneConstantValue)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePathEnvelope (exactBody)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (packedArity)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackFrameProofV2 (exact_FramePushZero exact_FramePushPositive)
open Paper16AccessibilityMilestoneStructuralStackFrameTargetsV1 (frameOn frameTerm)
open Paper16AccessibilityMilestoneStructuralStackValidatedPushTargetsV1
open Paper16AccessibilityMilestoneStructuralStackValidatedPushPrimitiveProofV1 (wire knownContext zeroSource positiveSource)
open Paper16AccessibilityMilestoneStructuralStackValidatedPushCheckedProofV1 (exact_CheckedPushAssembly)
attribute [local irreducible] programGraph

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
  exact exact_CheckedPushAssembly scalar cv B α Γ xs ⟨base,(wire scalar 1 (suc z) xs).mpr arg,syntaxReport,
    (knownContext cv dst xs (zeroSource ty u s dst ⟨c⟩)).mpr ctx⟩

#print axioms exact_ValidatedPushZero

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackValidatedPushZeroProofV2
