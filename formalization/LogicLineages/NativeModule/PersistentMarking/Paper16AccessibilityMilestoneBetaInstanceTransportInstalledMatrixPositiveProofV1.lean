module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixPositiveTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixInnerProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixOpenProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedAtomsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionLambdaProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierShapeLeafProofV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonGuardRecoveryProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonLambdaAcceptedChildProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonLambdaBetaTransportProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonAtomsOpenProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonAtomsNumericProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenRowsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverHeaderFieldsOpenProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalPairingOrderArithmeticProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixPositiveProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalControlGraphSupportProof
  (programRename projectionValue headTransport outputTransport valueUnique)
open ID1Completion.InternalTagArithmeticSyntaxProof (sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm)
open ID1Completion.InternalAcceptance (branch constantZero)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalOriginalPairingOrderArithmeticProof (withHyp)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z rawCons unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody unaryRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof
  (binaryInputsRename tripleInputsRename)
open NumberedWindowInternalLiteralSingletonDepthNumericProof (zeroDepthInstance)
open NumberedWindowInternalCoverSelectedValidityTargets (layout headerAt)
open NumberedWindowInternalCoverHeaderFieldsOpenProof (exact_OpenCoverHeaderFields)
open NumberedWindowInternalLiteralAtomicRawShapeProof (freeTerm bottomTerm)
open NumberedWindowInternalLiteralBetaLeafOpenProof (rawLambdaTerm)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundInstance singletonBound singletonBoundDispatch)
open NumberedWindowInternalLiteralSingletonLambdaMachineProof (singletonLambda singletonLambdaDispatch)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (boundTerm)
open NumberedWindowInternalLiteralSingletonShiftHitAtomsMachineProof (shiftHitLiterals)
open NumberedWindowInternalLiteralSingletonAtomsNumericProof (singletonSyntax)
open NumberedWindowInternalLiteralSingletonAtomsOpenProof
  (exact_OpenSingletonRetainFree exact_OpenSingletonRetainBottom)
open NumberedWindowInternalLiteralSingletonGuardRecoveryProof
  (exact_OpenAcceptedBetaSingletonSyntax exact_OpenAcceptedBetaSingletonLambdaChildGuards)
open NumberedWindowInternalLiteralSingletonLambdaAcceptedChildProof
  (exact_OpenAcceptedBetaLambdaChild rawLambdaTermRename)
open NumberedWindowInternalLiteralSingletonLambdaBetaTransportProof (exact_OpenInstanceBodyTransport)
open Paper16AccessibilityMilestoneCarrierShapeTargetsV2 (HeaderedSyntaxLeaf)
open Paper16AccessibilityMilestoneCarrierShapeLeafProofV2 (headersCases)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1 (singletonMatrixValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedAtomsProofV1 (exact_MatrixRetainedAtoms)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionLambdaProofV1 (exact_MatrixProjectedLambda)
open Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixOpenProofV1 (exact_OpenInstalledMatrixDispatch)
open Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixInnerProofV1
  (matrixRetapeThird exact_MatrixInnerPositive exact_MatrixAtPreparedBound)
open Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixPositiveTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem fromZero (P : Program 3) (a q out : OTerm α)
    (held : D B Γ (programGraph (zeroDepthInstance P) out ![a,q])) :
    D B Γ (programGraph P out ![a,z,q]) := by
  let xs : Fin 2 → OTerm α := ![a,q]
  apply compositionRecover P ![.projection 0,constantZero 2,.projection 1] out xs ![a,z,q] held
  intro i
  exact Fin.cases (projectionValue 0 xs) (Fin.cases (constantZeroValue xs)
    (Fin.cases (projectionValue 1 xs) (fun k => Fin.elim0 k))) i

private theorem atLambda (V : Program 1) (H : Program 2) (headered : HeaderedSyntaxLeaf V)
    (a ty body r : OTerm α)
    (seen : D B Γ (programGraph (matrixBetaAt V H) (suc r) ![a,rawLambdaTerm ty body])) :
    D B Γ (programGraph (singletonMatrixValue (boundInstance (shiftHitLiterals V H)))
      (suc r) ![a,z,rawLambdaTerm ty body]) := by
  let K := shiftHitLiterals V H
  let W := matrixFallbackAt V H
  let U := singletonBound V K W
  let R := singletonMatrixValue (boundInstance K)
  let q := rawLambdaTerm ty body
  let goal := programGraph R (suc r) ![a,z,q]
  have guards := exact_OpenAcceptedBetaSingletonLambdaChildGuards V K W a q ty body r ⟨refl _⟩ seen
  apply exact_OpenAcceptedBetaLambdaChild V K U a q ty body r goal ⟨refl _⟩ seen
  intro β j Δ result keep child equal
  have arg := renameInto guards.1 j Δ keep
  have src := renameInto guards.2.2 j Δ keep
  simp only [unaryRename,sucRelabel,zRelabel] at arg src
  have selected := exact_MatrixInnerPositive V H headered B β Δ (a.relabel j) (suc z)
    (body.relabel j) result arg src child
  let q' := rawLambdaTerm (ty.relabel j) (body.relabel j)
  let result' := rawLambdaTerm (ty.relabel j) result
  have whole := exact_MatrixProjectedLambda (boundInstance K) (a.relabel j) z
    (ty.relabel j) (body.relabel j) result selected
  simp only [goal,q,programRename,tripleInputsRename,sucRelabel,zRelabel,rawLambdaTermRename]
  exact outputTransport R (suc result') (suc (r.relabel j)) ![a.relabel j,z,q'] (equal.map symm) whole

set_option maxHeartbeats 600000 in
private theorem literal (V : Program 1) (H : Program 2) (headered : HeaderedSyntaxLeaf V)
    (tag arity : Nat) (fields : List (OTerm α)) (a out : OTerm α)
    (listed : (tag,arity) ∈ layout) (len : fields.length = arity)
    (inserted : D B Γ (unary V (suc z) a))
    (source : D B Γ (unary V (suc z) (rawCons (numeral tag) (packedBody fields))))
    (observed : D B Γ (programGraph (matrixBetaAt V H) (suc out) ![a,rawCons (numeral tag) (packedBody fields)])) :
    D B Γ (programGraph (singletonMatrixValue (boundInstance (shiftHitLiterals V H)))
      (suc out) ![a,z,rawCons (numeral tag) (packedBody fields)]) := by
  let K := shiftHitLiterals V H
  let U := singletonBound V K (matrixFallbackAt V H)
  let P := matrixDepthAt V H
  let R := singletonMatrixValue (boundInstance K)
  let F := singletonLambdaDispatch U
  have atDepth := fromZero P a (rawCons (numeral tag) (packedBody fields)) (suc out) observed
  by_cases free : tag = 0
  · subst tag
    have ar : arity = 2 := by simpa [layout] using listed
    rw [ar] at len
    rcases fields with _ | ⟨ty,_ | ⟨name,_ | ⟨extra,rest⟩⟩⟩ <;> simp at len
    let q := freeTerm ty name
    have retained := exact_OpenSingletonRetainFree V (branch (singletonSyntax V) (constantZero 3) (singletonBoundDispatch K F)) a z ty name inserted source
    have same := valueUnique P (suc q) (suc out) ![a,z,q] retained atDepth
    exact outputTransport R (suc q) (suc out) ![a,z,q] same
      ((exact_MatrixRetainedAtoms (boundInstance K) B α Γ a z ty).1 name)
  by_cases bound : tag = 1
  · subst tag
    have ar : arity = 2 := by simpa [layout] using listed
    rw [ar] at len
    rcases fields with _ | ⟨ty,_ | ⟨index,_ | ⟨extra,rest⟩⟩⟩ <;> simp at len
    exact exact_MatrixAtPreparedBound V K F a z ty index out inserted source atDepth
  by_cases binder : tag = 2
  · subst tag
    have ar : arity = 2 := by simpa [layout] using listed
    rw [ar] at len
    rcases fields with _ | ⟨ty,_ | ⟨body,_ | ⟨extra,rest⟩⟩⟩ <;> simp at len
    exact atLambda V H headered a ty body out observed
  by_cases bottom : tag = 3
  · subst tag
    have ar : arity = 1 := by simpa [layout] using listed
    rw [ar] at len
    rcases fields with _ | ⟨ty,_ | ⟨extra,rest⟩⟩ <;> simp at len
    let q := bottomTerm ty
    have retained := exact_OpenSingletonRetainBottom V (branch (singletonSyntax V) (constantZero 3) (singletonBoundDispatch K F)) a z ty inserted source
    have same := valueUnique P (suc q) (suc out) ![a,z,q] retained atDepth
    exact outputTransport R (suc q) (suc out) ![a,z,q] same
      (exact_MatrixRetainedAtoms (boundInstance K) B α Γ a z ty).2
  exact (exact_OpenInstalledMatrixDispatch V H B α Γ tag fields a z (suc out)
    free bound binder bottom inserted source).1 atDepth

theorem exact_OpenInstalledMatrixPositive : InstalledMatrixPositive := by
  intro V H headered B α Γ a q r observed
  let K := shiftHitLiterals V H
  let I := matrixBetaAt V H
  let W := singletonBound V K (matrixFallbackAt V H)
  let R := singletonMatrixValue (boundInstance K)
  let goal := programGraph R (suc r) ![a,z,q]
  obtain ⟨inserted,body⟩ := exact_OpenAcceptedBetaSingletonSyntax V K W a q r observed
  apply headersCases layout q goal (headered B α Γ q body)
  intro tag arity listed
  let A := headerAt tag arity q
  apply exact_OpenCoverHeaderFields tag arity B α (A :: Γ) q goal
    ⟨Derivation.hypothesis List.mem_cons_self⟩
  intro β j Δ fields keep len _ same
  let raw := q.relabel j
  let code := rawCons (numeral tag) (packedBody fields)
  let x := a.relabel j
  let o := suc (r.relabel j)
  have arg := renameInto (withHyp inserted A) j Δ keep
  have src := renameInto (withHyp body A) j Δ keep
  simp only [unaryRename,sucRelabel,zRelabel] at arg src
  have old := renameInto (withHyp observed A) j Δ keep
  simp only [programRename,binaryInputsRename,sucRelabel] at old
  have accepted := headTransport V (suc z) raw code Fin.elim0 same src
  have current := exact_OpenInstanceBodyTransport I o x raw code same old
  have produced := literal V H headered tag arity fields x (r.relabel j) listed len arg accepted current
  simp only [goal,programRename,tripleInputsRename,sucRelabel,zRelabel]
  exact matrixRetapeThird R o x z code raw (same.map symm) produced

#print axioms exact_OpenInstalledMatrixPositive

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixPositiveProofV1
