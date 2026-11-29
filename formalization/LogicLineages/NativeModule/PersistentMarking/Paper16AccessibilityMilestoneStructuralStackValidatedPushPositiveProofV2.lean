module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackValidatedPushTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackValidatedPushCheckedProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackValidatedPushPrimitiveProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFrameProofV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenCellProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackValidatedPushPositiveProofV2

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
