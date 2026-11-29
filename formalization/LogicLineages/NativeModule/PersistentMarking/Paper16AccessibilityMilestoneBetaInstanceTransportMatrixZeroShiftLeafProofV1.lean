module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftGuardProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedAtomsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftBoundOpenProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixStageBoundProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierShapeLeafProofV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenAboveSentenceProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralNeutralAtomProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceNormalizationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationStepPeelSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftLeafProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchElim)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionRecover)
open ID1Completion.InternalAcceptanceNormalizationProof (normalizeRecover)
open ID1Completion.InternalApplicationStepPeelSupportProof (andLeft andRight)
open ID1Completion.InternalControlGraphSupportProof (outputTransport)
open ID1Completion.InternalTagArithmeticSyntaxProof (liftBind varBind)
open ID1Completion.InternalTagArithmeticSupportProof (congSuc congTerm addZero)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z rawCons unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalCoverSelectedValidityTargets (header layout headerAny)
open NumberedWindowInternalLiteralNormalizedAuxSyntaxProof (unitAuxSyntax)
open NumberedWindowInternalCoverAuxSyntaxTargets (auxSyntax)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalLiteralNeutralAtomProof (zeroBelowSuccessor)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundShape)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (boundTerm exact_OpenLiteralOtherTag)
open NumberedWindowInternalLiteralSingletonBoundOpenAboveSentenceProof (boundTermSubst)
open Paper16AccessibilityMilestoneCarrierShapeLeafProofV2 (auxSyntaxNonAuxLeaf)
open Paper16AccessibilityMilestoneVariableFrontSyntaxTargetsV2
  (isVariableNode variableCheck variableFrontSyntax)
open Paper16AccessibilityMilestoneStructuralStackBoundSyntaxTargetsV1 (boundSyntax)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftBoundOpenProofV1 (exact_OpenMatrixShiftBound)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixStageBoundProofV1 (exact_MatrixValueAtBound)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedAtomsProofV1 (exact_MatrixRetainedAtoms)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftGuardProofV1 (exact_OpenZeroShiftGuard)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem boundIdentity (ty index : OTerm α) : D B Γ (zeroShiftRaw (boundTerm ty index)) := by
  let q := boundTerm ty index
  let raised := boundTerm ty (OrdinaryArithmetic.addTerm index z)
  have callback := (exact_OpenMatrixShiftBound B α Γ z z ty index).2 (zeroBelowSuccessor index)
  have actual := exact_MatrixValueAtBound matrixShiftBound B α Γ z z ty index raised callback
  have same := congTerm (boundTerm (ty.relabel Sum.inl) (.var (.inr 0))) (addZero (body := B) (Gamma := Γ) index)
  simp only [boundTermSubst,liftBind,varBind] at same
  exact outputTransport matrixShiftValue (suc raised) (suc q) ![z,z,q] ⟨congSuc same⟩ actual

set_option maxHeartbeats 540000 in
theorem exact_MatrixZeroShiftNonAux (V TV : Program 1) (tag arity : Nat)
    (fields : List (OTerm α)) (listed : (tag,arity) ∈ layout) (len : fields.length = arity)
    (notAux : tag ≠ 6)
    (accepted : D B Γ (unary (unitAuxSyntax (zeroShiftSyntax V TV) TV) (suc z)
      (rawCons (numeral tag) (packedBody fields)))) :
    D B Γ (zeroShiftRaw (rawCons (numeral tag) (packedBody fields))) := by
  by_cases isFree : tag = 0
  · subst tag
    have ar : arity = 2 := by simpa [layout] using listed
    rw [ar] at len
    rcases fields with _ | ⟨ty,_ | ⟨name,_ | ⟨extra,rest⟩⟩⟩ <;> simp at len
    exact (exact_MatrixRetainedAtoms matrixShiftBound B α Γ z z ty).1 name
  by_cases isBound : tag = 1
  · subst tag
    have ar : arity = 2 := by simpa [layout] using listed
    rw [ar] at len
    rcases fields with _ | ⟨ty,_ | ⟨index,_ | ⟨extra,rest⟩⟩⟩ <;> simp at len
    exact boundIdentity ty index
  let q := rawCons (numeral tag) (packedBody fields)
  let V' := zeroShiftSyntax V TV
  let L := boundSyntax TV (zeroShiftGuard V)
  let M := NumberedWindowInternalCoverSelectedValidityTargets.selectedValidity L
  have auxOff := exact_OpenLiteralOtherTag (B := B) (Γ := Γ) 6 tag 4 fields notAux
  have freeOff := exact_OpenLiteralOtherTag (B := B) (Γ := Γ) 0 tag 2 fields isFree
  have boundOff := exact_OpenLiteralOtherTag (B := B) (Γ := Γ) 1 tag 2 fields isBound
  have inner := normalizeRecover (auxSyntax V' TV) ![q] accepted
  have original := auxSyntaxNonAuxLeaf V' TV q auxOff inner
  have anyHeader := zeroBranchElim isVariableNode M (variableCheck TV) (suc z) ![q] freeOff original
  have guarded := andLeft (conjunctionRecover L (headerAny layout) ![q] anyHeader)
  have exactGuard := zeroBranchElim boundShape (zeroShiftGuard V) (variableCheck TV)
    (suc z) ![q] boundOff guarded
  exact andRight ((exact_OpenZeroShiftGuard V B α Γ q).1 exactGuard)

#print axioms exact_MatrixZeroShiftNonAux

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftLeafProofV1
