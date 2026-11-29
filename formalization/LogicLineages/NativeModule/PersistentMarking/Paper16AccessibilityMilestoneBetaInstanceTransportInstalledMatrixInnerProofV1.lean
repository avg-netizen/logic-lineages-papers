module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixPositiveTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixOpenProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedAtomsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixStageBoundProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierShapeLeafProofV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenLambdaProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenAboveExistenceProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonAtomsOpenProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenRowsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonAtomsNumericProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverHeaderFieldsOpenProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalPairingOrderArithmeticProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionEqualityProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixInnerProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptance (branch constantZero)
open ID1Completion.InternalGraphCompositionEqualityProof (graphInputTransport)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalControlGraphSupportProof (programRename outputTransport valueUnique)
open ID1Completion.InternalSourceInversionSupportProof (onEquality)
open ID1Completion.InternalOriginalPairingOrderArithmeticProof (withHyp)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm sucNeZeroApply)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z rawCons unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody unaryRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalCoverSelectedValidityTargets (layout headerAt)
open NumberedWindowInternalCoverHeaderFieldsOpenProof (exact_OpenCoverHeaderFields)
open NumberedWindowInternalFreshProbeProof (optionGraphCases)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundInstance singletonBound singletonBoundDispatch)
open NumberedWindowInternalLiteralSingletonAtomsNumericProof (singletonSyntax)
open NumberedWindowInternalLiteralSingletonShiftHitAtomsMachineProof (shiftHitLiterals)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (boundTerm exact_OpenBoundProgram)
open NumberedWindowInternalLiteralSingletonBoundOpenAboveExistenceProof (boundTermRename)
open NumberedWindowInternalLiteralSingletonBoundOpenLambdaProof (exact_OpenSingletonBoundOtherTagRecover)
open NumberedWindowInternalLiteralAtomicRawShapeProof (freeTerm bottomTerm)
open NumberedWindowInternalLiteralSingletonAtomsOpenProof
  (exact_OpenSingletonRetainFree exact_OpenSingletonRetainBottom)
open Paper16AccessibilityMilestoneCarrierShapeTargetsV2 (HeaderedSyntaxLeaf)
open Paper16AccessibilityMilestoneCarrierShapeLeafProofV2 (headersCases)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1 (singletonMatrixValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixStageBoundProofV1 (exact_MatrixValueAtBound)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedAtomsProofV1 (exact_MatrixRetainedAtoms)
open Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixOpenProofV1 (exact_OpenMatrixSeedValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixPositiveTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

theorem matrixRetapeThird (P : Program 3) (out a d q physical : OTerm α)
    (eq : D B Γ (eqn q physical))
    (held : D B Γ (programGraph P out ![a,d,q])) :
    D B Γ (programGraph P out ![a,d,physical]) := by
  unfold programGraph at held ⊢
  apply graphInputTransport B α 3 Γ _ out ![a,d,q] ![a,d,physical] _ held
  intro i
  rw [onEquality]
  exact Fin.cases ⟨refl a⟩ (Fin.cases ⟨refl d⟩ (Fin.cases eq (fun k => Fin.elim0 k))) i

theorem exact_MatrixAtPreparedBound (V : Program 1) (K : Program 2) (U : Program 3)
    (a d ty index out : OTerm α)
    (inserted : D B Γ (unary V (suc z) a))
    (source : D B Γ (unary V (suc z) (boundTerm ty index)))
    (observed : D B Γ (programGraph (singletonBound V K U) (suc out) ![a,d,boundTerm ty index])) :
    D B Γ (programGraph (singletonMatrixValue (boundInstance K)) (suc out) ![a,d,boundTerm ty index]) := by
  let P := singletonBound V K U
  let M := singletonMatrixValue (boundInstance K)
  let q := boundTerm ty index
  have carry {β : Type} (j : α → β) (Δ : List (Formula β)) (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ) :
      D B Δ (unary V (suc z) (a.relabel j)) ∧
      D B Δ (unary V (suc z) (boundTerm (ty.relabel j) (index.relabel j))) ∧
      D B Δ (programGraph P (suc (out.relabel j)) ![a.relabel j,d.relabel j,boundTerm (ty.relabel j) (index.relabel j)]) := by
    refine ⟨?_,?_,?_⟩
    · simpa only [unaryRename,sucRelabel,zRelabel] using renameInto inserted j Δ keep
    · simpa only [unaryRename,sucRelabel,zRelabel,boundTermRename] using renameInto source j Δ keep
    · simpa only [programRename,tripleInputsRename,sucRelabel,boundTermRename] using renameInto observed j Δ keep
  apply optionGraphCases (boundInstance K) ![a,d,q] _
  · intro β j Δ keep failed
    simp only [tripleInputsRename,zRelabel,q,boundTermRename] at failed
    obtain ⟨argOK,srcOK,held⟩ := carry j Δ keep
    have zero := exact_OpenBoundProgram V K U (a.relabel j) (d.relabel j) (ty.relabel j) (index.relabel j)
      z argOK srcOK failed
    obtain ⟨bad⟩ := valueUnique P (suc (out.relabel j)) z
      ![a.relabel j,d.relabel j,boundTerm (ty.relabel j) (index.relabel j)] held zero
    exact ⟨Derivation.explosion (sucNeZeroApply bad)⟩
  · intro β j Δ value keep hit
    simp only [tripleInputsRename,q,boundTermRename] at hit
    obtain ⟨argOK,srcOK,held⟩ := carry j Δ keep
    let input := ![a.relabel j,d.relabel j,boundTerm (ty.relabel j) (index.relabel j)]
    have succeeds := exact_OpenBoundProgram V K U (a.relabel j) (d.relabel j) (ty.relabel j) (index.relabel j)
      (suc value) argOK srcOK hit
    have eq := valueUnique P (suc value) (suc (out.relabel j)) input succeeds held
    have raw := exact_MatrixValueAtBound (boundInstance K) B β Δ (a.relabel j) (d.relabel j)
      (ty.relabel j) (index.relabel j) value hit
    simp only [programRename,tripleInputsRename,sucRelabel,boundTermRename]
    exact outputTransport M (suc value) (suc (out.relabel j)) input eq raw

set_option maxHeartbeats 540000 in
private theorem literal (V : Program 1) (H : Program 2) (tag arity : Nat) (fields : List (OTerm α))
    (a d out : OTerm α) (listed : (tag,arity) ∈ layout) (len : fields.length = arity)
    (inserted : D B Γ (unary V (suc z) a))
    (p : D B Γ (unary V (suc z) (rawCons (numeral tag) (packedBody fields))))
    (observed : D B Γ (programGraph (singletonBound V (shiftHitLiterals V H) (matrixFallbackAt V H))
      (suc out) ![a,d,rawCons (numeral tag) (packedBody fields)])) :
    D B Γ (programGraph (singletonMatrixValue (boundInstance (shiftHitLiterals V H)))
      (suc out) ![a,d,rawCons (numeral tag) (packedBody fields)]) := by
  let K := shiftHitLiterals V H
  let W := matrixFallbackAt V H
  let P := singletonBound V K W
  let R := singletonMatrixValue (boundInstance K)
  by_cases isFree : tag = 0
  · subst tag
    have ar : arity = 2 := by simpa [layout] using listed
    rw [ar] at len
    rcases fields with _ | ⟨ty,_ | ⟨name,_ | ⟨extra,rest⟩⟩⟩ <;> simp at len
    let q := freeTerm ty name
    have computed := exact_OpenSingletonRetainFree V
      (branch (singletonSyntax V) (constantZero 3) (singletonBoundDispatch K W)) a d ty name inserted p
    have eq := valueUnique P (suc q) (suc out) ![a,d,q] computed observed
    exact outputTransport R (suc q) (suc out) ![a,d,q] eq
      ((exact_MatrixRetainedAtoms (boundInstance K) B α Γ a d ty).1 name)
  by_cases isBound : tag = 1
  · subst tag
    have ar : arity = 2 := by simpa [layout] using listed
    rw [ar] at len
    rcases fields with _ | ⟨ty,_ | ⟨index,_ | ⟨extra,rest⟩⟩⟩ <;> simp at len
    exact exact_MatrixAtPreparedBound V K W a d ty index out inserted p observed
  by_cases isBottom : tag = 3
  · subst tag
    have ar : arity = 1 := by simpa [layout] using listed
    rw [ar] at len
    rcases fields with _ | ⟨ty,_ | ⟨extra,rest⟩⟩ <;> simp at len
    let q := bottomTerm ty
    have computed := exact_OpenSingletonRetainBottom V
      (branch (singletonSyntax V) (constantZero 3) (singletonBoundDispatch K W)) a d ty inserted p
    have eq := valueUnique P (suc q) (suc out) ![a,d,q] computed observed
    exact outputTransport R (suc q) (suc out) ![a,d,q] eq
      (exact_MatrixRetainedAtoms (boundInstance K) B α Γ a d ty).2
  let q := rawCons (numeral tag) (packedBody fields)
  have fallback := exact_OpenSingletonBoundOtherTagRecover V K W tag fields a d (suc out)
    isFree isBound isBottom inserted p observed
  exact (exact_OpenMatrixSeedValue V K B α Γ a d q (suc out) inserted p).1 fallback

theorem exact_MatrixInnerPositive : MatrixInnerPositive := by
  intro V H headered B α Γ a d q r K inserted source seen
  let P := singletonBound V K (matrixFallbackAt V H)
  let R := singletonMatrixValue (boundInstance K)
  let goal := programGraph R (suc r) ![a,d,q]
  apply headersCases layout q goal (headered B α Γ q source)
  intro tag arity listed
  let A := headerAt tag arity q
  apply exact_OpenCoverHeaderFields tag arity B α (A :: Γ) q goal
    ⟨Derivation.hypothesis List.mem_cons_self⟩
  intro β j Δ fields keep len _ eq
  let raw := q.relabel j
  let code := rawCons (numeral tag) (packedBody fields)
  let x := a.relabel j
  let y := d.relabel j
  let o := suc (r.relabel j)
  have inserted' := renameInto (withHyp inserted A) j Δ keep
  have source' := renameInto (withHyp source A) j Δ keep
  simp only [unaryRename,sucRelabel,zRelabel] at inserted' source'
  have actual := renameInto (withHyp seen A) j Δ keep
  simp only [programRename,tripleInputsRename,sucRelabel] at actual
  have p := ID1Completion.InternalControlGraphSupportProof.headTransport V (suc z) raw code Fin.elim0 eq source'
  have produced := literal V H tag arity fields x y (r.relabel j) listed len inserted' p
    (matrixRetapeThird P o x y raw code eq actual)
  simp only [goal,programRename,tripleInputsRename,sucRelabel]
  exact matrixRetapeThird R o x y code raw (eq.map symm) produced

#print axioms exact_MatrixAtPreparedBound
#print axioms exact_MatrixInnerPositive

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixInnerProofV1
