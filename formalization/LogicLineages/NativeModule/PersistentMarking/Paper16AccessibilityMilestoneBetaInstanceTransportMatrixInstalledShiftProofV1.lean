module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInstalledShiftTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftReportProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftBoundOpenProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixStageBoundProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedAtomsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierShapeLeafProofV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonShiftHitAtomsOpenProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralNeutralAtomProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverHeaderFieldsOpenProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalPairingOrderArithmeticProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInstalledShiftProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalControlGraphSupportProof (programRename headTransport valueUnique outputTransport)
open ID1Completion.InternalTagArithmeticSyntaxProof (sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalOriginalPairingOrderArithmeticProof (withHyp)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z rawCons unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody unaryRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalCoverSelectedValidityTargets (headerAt layout)
open NumberedWindowInternalCoverHeaderFieldsOpenProof (exact_OpenCoverHeaderFields)
open NumberedWindowInternalLiteralNeutralAtomProof (zeroBelowSuccessor)
open NumberedWindowInternalLiteralAtomicRawShapeProof (freeTerm bottomTerm)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (boundTerm)
open NumberedWindowInternalLiteralSingletonShiftHitAtomsMachineProof (shiftHitLiterals)
open NumberedWindowInternalLiteralSingletonShiftHitAtomsOpenProof
  (exact_OpenShiftHitLiteralsFree exact_OpenShiftHitLiteralsBound exact_OpenShiftHitLiteralsBottom
    exact_OpenShiftHitLiteralsOtherTag)
open Paper16AccessibilityMilestoneCarrierShapeTargetsV2 (HeaderedSyntaxLeaf)
open Paper16AccessibilityMilestoneCarrierShapeLeafProofV2 (headersCases)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftReportProofV1 (exact_OpenMatrixShiftReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftBoundOpenProofV1 (exact_OpenMatrixShiftBound)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixStageBoundProofV1 (exact_MatrixValueAtBound)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedAtomsProofV1 (exact_MatrixRetainedAtoms)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInstalledShiftTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem align (V : Program 1) (raw amount actual out : OTerm α)
    (typed : D B Γ (unary V (suc z) raw))
    (found : D B Γ (programGraph (matrixShiftHit V) out ![raw,amount]))
    (fib : D B Γ (programGraph matrixShiftValue actual ![amount,z,raw]))
    (promoted : D B Γ (programGraph (shiftHitLiterals V (matrixShiftHit V)) actual ![raw,amount])) :
    D B Γ (programGraph (shiftHitLiterals V (matrixShiftHit V)) out ![raw,amount]) := by
  let P := matrixShiftHit V
  have known := (exact_OpenMatrixShiftReport V B α Γ raw amount z actual typed).2.mpr fib
  have equal := valueUnique P actual out ![raw,amount] known found
  exact outputTransport (shiftHitLiterals V P) actual out ![raw,amount] equal promoted

set_option maxHeartbeats 420000 in
private theorem literal (V : Program 1) (tag arity : Nat) (fields : List (OTerm α))
    (amount out : OTerm α) (listed : (tag,arity) ∈ layout) (len : fields.length = arity)
    (typed : D B Γ (unary V (suc z) (rawCons (numeral tag) (packedBody fields))))
    (found : D B Γ (programGraph (matrixShiftHit V) out ![rawCons (numeral tag) (packedBody fields),amount])) :
    D B Γ (programGraph (shiftHitLiterals V (matrixShiftHit V)) out
      ![rawCons (numeral tag) (packedBody fields),amount]) := by
  by_cases h₀ : tag = 0
  · subst tag
    have ar : arity = 2 := by simpa [layout] using listed
    rw [ar] at len
    rcases fields with _ | ⟨ty,_ | ⟨name,_ | ⟨extra,rest⟩⟩⟩ <;> simp at len
    exact align V (freeTerm ty name) amount (suc (freeTerm ty name)) out typed found
      ((exact_MatrixRetainedAtoms matrixShiftBound B α Γ amount z ty).1 name)
      (exact_OpenShiftHitLiteralsFree V (matrixShiftHit V) ty name amount typed)
  by_cases h₁ : tag = 1
  · subst tag
    have ar : arity = 2 := by simpa [layout] using listed
    rw [ar] at len
    rcases fields with _ | ⟨ty,_ | ⟨index,_ | ⟨extra,rest⟩⟩⟩ <;> simp at len
    let increased := OrdinaryArithmetic.addTerm index amount
    have callback := (exact_OpenMatrixShiftBound B α Γ amount z ty index).2 (zeroBelowSuccessor index)
    exact align V (boundTerm ty index) amount (suc (boundTerm ty increased)) out typed found
      (exact_MatrixValueAtBound matrixShiftBound B α Γ amount z ty index (boundTerm ty increased) callback)
      (exact_OpenShiftHitLiteralsBound V (matrixShiftHit V) ty index amount typed)
  by_cases h₃ : tag = 3
  · subst tag
    have ar : arity = 1 := by simpa [layout] using listed
    rw [ar] at len
    rcases fields with _ | ⟨ty,_ | ⟨extra,rest⟩⟩ <;> simp at len
    exact align V (bottomTerm ty) amount (suc (bottomTerm ty)) out typed found
      (exact_MatrixRetainedAtoms matrixShiftBound B α Γ amount z ty).2
      (exact_OpenShiftHitLiteralsBottom V (matrixShiftHit V) ty amount typed)
  exact exact_OpenShiftHitLiteralsOtherTag V (matrixShiftHit V) tag fields amount out h₀ h₁ h₃ typed found

private theorem forward (V : Program 1) (headered : HeaderedSyntaxLeaf V) (raw amount out : OTerm α)
    (typed : D B Γ (unary V (suc z) raw))
    (found : D B Γ (programGraph (matrixShiftHit V) out ![raw,amount])) :
    D B Γ (programGraph (shiftHitLiterals V (matrixShiftHit V)) out ![raw,amount]) := by
  let P := matrixShiftHit V
  let Q := shiftHitLiterals V P
  let goal := programGraph Q out ![raw,amount]
  apply headersCases layout raw goal (headered B α Γ raw typed)
  intro tag arity listed
  let A := headerAt tag arity raw
  apply exact_OpenCoverHeaderFields tag arity B α (A :: Γ) raw goal
    ⟨Derivation.hypothesis List.mem_cons_self⟩
  intro β j Δ fields keep len _ equal
  let q := raw.relabel j
  let a := amount.relabel j
  let r := out.relabel j
  let physical := rawCons (numeral tag) (packedBody fields)
  have valid := renameInto (withHyp typed A) j Δ keep
  simp only [unaryRename,sucRelabel,zRelabel] at valid
  have old := renameInto (withHyp found A) j Δ keep
  simp only [programRename,binaryInputsRename] at old
  have admitted := headTransport V (suc z) q physical Fin.elim0 equal valid
  have computed := headTransport P r q physical ![a] equal old
  have evaluated := literal V tag arity fields a r listed len admitted computed
  have result := headTransport Q r physical q ![a] (equal.map symm) evaluated
  simp only [goal,programRename,binaryInputsRename]
  change D B Δ (programGraph Q r (Fin.cons q ![a]))
  exact result

theorem exact_OpenInstalledMatrixShiftReport : OpenInstalledMatrixShiftReport := by
  intro V headered B α Γ raw amount out typed
  let P := matrixShiftHit V
  let Q := shiftHitLiterals V P
  have h0 := (exact_OpenMatrixShiftReport V B α Γ raw amount z out typed).2
  constructor
  · intro accepted
    apply h0.mp
    apply programCases P ![raw,amount] _
    intro β j Δ value keep evaluated
    simp only [binaryInputsRename] at evaluated
    have yes := renameInto typed j Δ keep
    simp only [unaryRename,sucRelabel,zRelabel] at yes
    have hits := renameInto accepted j Δ keep
    simp only [programRename,binaryInputsRename] at hits
    let q := raw.relabel j
    let a := amount.relabel j
    let r := out.relabel j
    have old := forward V headered q a value yes evaluated
    have same := valueUnique Q value r ![q,a] old hits
    simpa only [programRename,binaryInputsRename] using outputTransport P value r ![q,a] same evaluated
  · intro core
    exact forward V headered raw amount out typed (h0.mpr core)

#print axioms exact_OpenInstalledMatrixShiftReport

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInstalledShiftProofV1
