module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionRawTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroRouteTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionScopeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionChildProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionConstructorsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionLambdaProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroRouteProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedAtomsProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldCellProgramProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawRunRootTapeProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalPairingOrderArithmeticProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionFieldsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalPairingOrderArithmeticProof (withHyp)
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalEqualityTest (equalityTest)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelope (applyUnary exactBody)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z rawCons unary)
open NumberedWindowInternalSparseFieldCell (cellGood cellHead cellTail)
open NumberedWindowInternalSparseFieldCellProgramProof (nilReject)
open NumberedWindowInternalSparseRawRunRootTapeProof (rejectLeft)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationRawTargetsV1 (matrixHeaders)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionScopeProofV1 (exact_MatrixFusionBoundUse)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionChildProofV1 (exact_MatrixFusionParent)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionConstructorsProofV1
  (exact_MatrixFusionOrdinary exact_MatrixFusionNumbered exact_MatrixFusionApplication)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionLambdaProofV1 (exact_MatrixFusionLambda)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroRouteTargetsV1 (MatrixNoTermHeader)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroRouteProofV1
  (exact_MatrixTermZeroRoute exact_MatrixArgsZeroRoute)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedAtomsProofV1 (exact_MatrixRetainedAtoms)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionRawTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem observedColumn (term : Bool) (F G J : Program 3)
    (raw env arg pushed depth hi lo intermediate result : OTerm α)
    (first : D B Γ (matrixColumnReport term F env (suc depth) raw hi))
    (last : D B Γ (matrixColumnReport term J pushed depth raw lo))
    (middle : D B Γ (matrixColumnReport term G arg depth hi lo)) :
    D B Γ (fusionColumn term F G J raw env arg pushed depth intermediate result) := by
  let A := matrixColumnReport term F env (suc depth) raw intermediate ⊓
    matrixColumnReport term J pushed depth raw result
  have active : Derivation B (A :: Γ) A := Derivation.hypothesis List.mem_cons_self
  have conclusion := exact_MatrixFusionParent term F G J B α (A :: Γ) raw env arg pushed depth
    hi lo intermediate result (withHyp first A) (withHyp last A) (withHyp middle A)
    ⟨Derivation.conjunctionLeft active⟩ ⟨Derivation.conjunctionRight active⟩
  exact conclusion.map Derivation.implicationIntroduction

private theorem noHeaderAtZero (bound : Program 3) : MatrixNoTermHeader bound B Γ (z : OTerm α) := by
  intro tag arity atTag _
  let Y := conjunction (.composition equalityTest ![cellHead,literal 1 tag]) (applyUnary (exactBody arity) cellTail)
  exact rejectLeft cellGood Y ![z] nilReject

theorem exact_MatrixFusionRejectedTerm (F G J : Program 3)
    (raw env arg pushed depth intermediate result : OTerm α)
    (reject : ∀ bound, MatrixNoTermHeader bound B Γ raw) :
    D B Γ (fusionColumn true F G J raw env arg pushed depth intermediate result) :=
  observedColumn true F G J raw env arg pushed depth z z intermediate result
    (exact_MatrixTermZeroRoute F B α Γ env (suc depth) raw (reject F))
    (exact_MatrixTermZeroRoute J B α Γ pushed depth raw (reject J))
    (exact_MatrixTermZeroRoute G B α Γ arg depth z (noHeaderAtZero G))

theorem exact_MatrixFusionRejectedArgs (F G J : Program 3)
    (raw env arg pushed depth intermediate result : OTerm α)
    (reject : D B Γ (unary cellGood z raw)) :
    D B Γ (fusionColumn false F G J raw env arg pushed depth intermediate result) :=
  observedColumn false F G J raw env arg pushed depth z z intermediate result
    (exact_MatrixArgsZeroRoute F B α Γ env (suc depth) raw reject)
    (exact_MatrixArgsZeroRoute J B α Γ pushed depth raw reject)
    (exact_MatrixArgsZeroRoute G B α Γ arg depth z nilReject)

set_option maxHeartbeats 600000 in
theorem exact_MatrixFusionFields : MatrixFusionFields := by
  intro F G J B α Γ tag arity fields env arg pushed depth intermediate result raw listed len earlier policy
  dsimp only [raw] at earlier ⊢
  simp only [matrixHeaders,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with tag0|tag1|tag2|tag3|tag4|tag5|tag6
  · cases tag0
    rcases fields with _ | ⟨ty,_ | ⟨name,_ | ⟨extra,rest⟩⟩⟩ <;> simp at len
    let q := namedTerm 0 ty name
    exact observedColumn true F G J q env arg pushed depth q q intermediate result
      ((exact_MatrixRetainedAtoms F B α Γ env (suc depth) ty).1 name)
      ((exact_MatrixRetainedAtoms J B α Γ pushed depth ty).1 name)
      ((exact_MatrixRetainedAtoms G B α Γ arg depth ty).1 name)
  · cases tag1
    rcases fields with _ | ⟨ty,_ | ⟨index,_ | ⟨extra,rest⟩⟩⟩ <;> simp at len
    exact exact_MatrixFusionBoundUse F G J env arg pushed ![depth,ty,index,intermediate,result] policy
  · cases tag2
    rcases fields with _ | ⟨ty,_ | ⟨child,_ | ⟨extra,rest⟩⟩⟩ <;> simp at len
    exact exact_MatrixFusionLambda F G J B α Γ ty child env arg pushed depth intermediate result earlier policy
  · cases tag3
    rcases fields with _ | ⟨ty,_ | ⟨extra,rest⟩⟩ <;> simp at len
    let q := rawCons (numeral 3) (rawCons ty z)
    exact observedColumn true F G J q env arg pushed depth q q intermediate result
      (exact_MatrixRetainedAtoms F B α Γ env (suc depth) ty).2
      (exact_MatrixRetainedAtoms J B α Γ pushed depth ty).2
      (exact_MatrixRetainedAtoms G B α Γ arg depth ty).2
  · cases tag4
    rcases fields with _ | ⟨head,_ | ⟨args,_ | ⟨extra,rest⟩⟩⟩ <;> simp at len
    exact exact_MatrixFusionOrdinary F G J B α Γ head args env arg pushed depth intermediate result earlier policy
  · cases tag5
    rcases fields with _ | ⟨head,_ | ⟨ty,_ | ⟨ident,_ | ⟨left,_ | ⟨right,_ | ⟨extra,rest⟩⟩⟩⟩⟩⟩ <;> simp at len
    exact exact_MatrixFusionNumbered F G J B α Γ head ty ident left right env arg pushed depth
      intermediate result earlier policy
  · cases tag6
    rcases fields with _ | ⟨dom,_ | ⟨cod,_ | ⟨fn,_ | ⟨param,_ | ⟨extra,rest⟩⟩⟩⟩⟩ <;> simp at len
    exact exact_MatrixFusionApplication F G J B α Γ dom cod fn param env arg pushed depth
      intermediate result earlier policy

#print axioms exact_MatrixFusionRejectedTerm
#print axioms exact_MatrixFusionRejectedArgs
#print axioms exact_MatrixFusionFields

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionFieldsProofV1
