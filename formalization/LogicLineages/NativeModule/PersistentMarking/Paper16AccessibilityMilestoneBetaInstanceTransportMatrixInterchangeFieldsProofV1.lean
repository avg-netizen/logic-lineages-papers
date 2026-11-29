module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeFieldsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeUnaryProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeBinaryProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangePassProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeCompareProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeScopeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroRouteProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedAtomsProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldCellProgramProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawRunRootTapeProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeFieldsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelope (applyUnary exactBody)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons z)
open NumberedWindowInternalSparseFieldCell (cellGood cellHead cellTail)
open NumberedWindowInternalSparseFieldCellProgramProof (nilReject)
open NumberedWindowInternalSparseRawRunRootTapeProof (rejectLeft)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalCoverTypeLeavesTargets (typeLeafTerm)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationRawTargetsV1 (matrixHeaders)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroRouteTargetsV1 (MatrixNoTermHeader)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroRouteProofV1
  (exact_MatrixTermZeroRoute exact_MatrixArgsZeroRoute)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedAtomsProofV1 (exact_MatrixRetainedAtoms)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangePassTargetsV1 (MatrixInterchangeReports)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangePassProofV1 (exact_InterchangeColumnApply)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeCompareProofV1 (exact_MatrixInterchangeCompare)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeScopeProofV1 (exact_InterchangeBoundUse)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeUnaryProofV1 (exact_OpenMatrixInterchangeUnary)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeBinaryProofV1 (exact_OpenMatrixInterchangeBinary)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeFieldsTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem noHeaderAtZero (bound : Program 3) : MatrixNoTermHeader bound B Γ (z : OTerm α) := by
  intro tag arity _ _
  let Y := conjunction (.composition equalityTest ![cellHead,literal 1 tag]) (applyUnary (exactBody arity) cellTail)
  exact rejectLeft cellGood Y ![z] nilReject

theorem exact_OpenMatrixInterchangeRejectedTerm : OpenMatrixInterchangeRejectedTerm := by
  intro F G J L B α Γ raw a b c e af bf cf ef d li lo ri ro rejected original
  exact exact_MatrixInterchangeCompare true F G J L B α Γ raw a b c e af bf cf ef d li lo ri ro z z z z
    original
    ⟨exact_MatrixTermZeroRoute F B α Γ a (OrdinaryArithmetic.addTerm af d) raw (rejected F),
      exact_MatrixTermZeroRoute G B α Γ b (OrdinaryArithmetic.addTerm bf d) z (noHeaderAtZero G),
      exact_MatrixTermZeroRoute J B α Γ c (OrdinaryArithmetic.addTerm cf d) raw (rejected J),
      exact_MatrixTermZeroRoute L B α Γ e (OrdinaryArithmetic.addTerm ef d) z (noHeaderAtZero L)⟩
    ⟨refl _⟩

theorem exact_OpenMatrixInterchangeRejectedArgs : OpenMatrixInterchangeRejectedArgs := by
  intro F G J L B α Γ raw a b c e af bf cf ef d li lo ri ro rejected original
  exact exact_MatrixInterchangeCompare false F G J L B α Γ raw a b c e af bf cf ef d li lo ri ro z z z z
    original
    ⟨exact_MatrixArgsZeroRoute F B α Γ a (OrdinaryArithmetic.addTerm af d) raw rejected,
      exact_MatrixArgsZeroRoute G B α Γ b (OrdinaryArithmetic.addTerm bf d) z nilReject,
      exact_MatrixArgsZeroRoute J B α Γ c (OrdinaryArithmetic.addTerm cf d) raw rejected,
      exact_MatrixArgsZeroRoute L B α Γ e (OrdinaryArithmetic.addTerm ef d) z nilReject⟩
    ⟨refl _⟩

set_option maxHeartbeats 830000 in
theorem exact_OpenMatrixInterchangeFields : OpenMatrixInterchangeFields := by
  intro F G J L B α Γ tag arity fields a b c e af bf cf ef d li lo ri ro raw listed len prior policy original
  simp only [matrixHeaders,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with tag0|tag1|tag2|tag3|tag4|tag5|tag6
  · cases tag0
    rcases fields with _ | ⟨t,_ | ⟨n,_ | ⟨extra,rest⟩⟩⟩ <;> simp at len
    let q := namedTerm 0 t n
    exact exact_MatrixInterchangeCompare true F G J L B α Γ raw a b c e af bf cf ef d li lo ri ro q q q q
      original
      ⟨(exact_MatrixRetainedAtoms F B α Γ a (OrdinaryArithmetic.addTerm af d) t).1 n,
        (exact_MatrixRetainedAtoms G B α Γ b (OrdinaryArithmetic.addTerm bf d) t).1 n,
        (exact_MatrixRetainedAtoms J B α Γ c (OrdinaryArithmetic.addTerm cf d) t).1 n,
        (exact_MatrixRetainedAtoms L B α Γ e (OrdinaryArithmetic.addTerm ef d) t).1 n⟩
      ⟨refl _⟩
  · cases tag1
    rcases fields with _ | ⟨t,_ | ⟨n,_ | ⟨extra,rest⟩⟩⟩ <;> simp at len
    exact exact_InterchangeColumnApply true F G J L raw a b c e af bf cf ef d li lo ri ro
      (exact_InterchangeBoundUse F G J L a b c e af bf cf ef ![t,n,d,li,lo,ri,ro] policy) original
  · cases tag2
    rcases fields with _ | ⟨t,_ | ⟨child,_ | ⟨extra,rest⟩⟩⟩ <;> simp at len
    exact exact_OpenMatrixInterchangeUnary true F G J L B α Γ t child a b c e af bf cf ef d li lo ri ro
      prior policy original
  · cases tag3
    rcases fields with _ | ⟨t,_ | ⟨extra,rest⟩⟩ <;> simp at len
    let q := typeLeafTerm t
    exact exact_MatrixInterchangeCompare true F G J L B α Γ raw a b c e af bf cf ef d li lo ri ro q q q q
      original
      ⟨(exact_MatrixRetainedAtoms F B α Γ a (OrdinaryArithmetic.addTerm af d) t).2,
        (exact_MatrixRetainedAtoms G B α Γ b (OrdinaryArithmetic.addTerm bf d) t).2,
        (exact_MatrixRetainedAtoms J B α Γ c (OrdinaryArithmetic.addTerm cf d) t).2,
        (exact_MatrixRetainedAtoms L B α Γ e (OrdinaryArithmetic.addTerm ef d) t).2⟩
      ⟨refl _⟩
  · cases tag4
    rcases fields with _ | ⟨h,_ | ⟨args,_ | ⟨extra,rest⟩⟩⟩ <;> simp at len
    exact exact_OpenMatrixInterchangeUnary false F G J L B α Γ h args a b c e af bf cf ef d li lo ri ro
      prior policy original
  · cases tag5
    rcases fields with _ | ⟨h,_ | ⟨t,_ | ⟨k,_ | ⟨left,_ | ⟨right,_ | ⟨extra,rest⟩⟩⟩⟩⟩⟩ <;> simp at len
    exact exact_OpenMatrixInterchangeBinary .numbered F G J L B α Γ h t k left right
      a b c e af bf cf ef d li lo ri ro prior policy original
  · cases tag6
    rcases fields with _ | ⟨h,_ | ⟨t,_ | ⟨left,_ | ⟨right,_ | ⟨extra,rest⟩⟩⟩⟩⟩ <;> simp at len
    exact exact_OpenMatrixInterchangeBinary .auxiliary F G J L B α Γ h t z left right
      a b c e af bf cf ef d li lo ri ro prior policy original

#print axioms exact_OpenMatrixInterchangeFields
#print axioms exact_OpenMatrixInterchangeRejectedTerm
#print axioms exact_OpenMatrixInterchangeRejectedArgs

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeFieldsProofV1
