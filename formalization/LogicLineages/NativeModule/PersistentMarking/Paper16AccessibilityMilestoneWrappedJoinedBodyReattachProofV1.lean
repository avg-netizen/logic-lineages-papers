module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedBodyReattachTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedRootCasesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixTermRowProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepExtProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLambdaPrefixScopeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralPositiveBooleanProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof

/-! Frozen targets SHA-256 `ffdab240349ee16384f2e32c8c7b73e7ad870bb4ad9f0fcbe7b1b351646cf8e8`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedBodyReattachProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalControlGraphSupportProof (projectionValue programRename)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl trans)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalLiteralRootDispatchNumericProof (shapes)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixTermRowProofV1 (exact_MatrixRawConsCongruence)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (markPayload lowerPayload)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeProof (optionGraphCases)
open NumberedWindowInternalLiteralLambdaPrefixScopeProof (fiveInputsRename)
open NumberedWindowInternalLiteralPositiveBooleanProof (exact_OpenPositiveConjunction)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparsePathEnvelope (nodeGood)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof (onTape)
open NumberedWindowInternalSparseRawTick (rootTest)
open Paper16AccessibilityMilestoneConstructorStepExtProofV1 (exact_ExtIntroNonRoot exact_ExtIntroOtherRoot)
open Paper16AccessibilityMilestoneWrappedJoinedRootCasesProofV1 (exact_OpenStrictDualRootPayloadCases)
open Paper16AccessibilityMilestoneWrappedJoinedBodyReattachTargetsV2

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem positiveRoot (q w r n : OTerm α)
    (yes : D B Γ (programGraph rootTest (suc n) ![q,w,r])) :
    D B Γ (bit rootTest ![q,w,r]) := by
  let xs : Fin 3 → OTerm α := ![q,w,r]
  let node := nodeGood (literal 1 0) 1
  have shape : D B Γ (unary node (suc n) w) := by
    apply compositionRecover node (fun _ : Fin 1 => .projection 1) (suc n) xs ![w] yes
    intro i
    obtain rfl := Fin.eq_zero i
    exact projectionValue 1 xs
  have accepted : D B Γ (unary node (suc z) w) := by
    unfold unary node nodeGood at shape ⊢
    exact exact_OpenPositiveConjunction _ _ ![w] n shape
  exact onTape node 1 (suc z) xs accepted

set_option maxHeartbeats 570000 in
theorem exact_RawReattachFromFiveRootsAt : RawReattachFromFiveRootsAt := by
  intro S K C s leaf other rawBase base rawT V T cv tv i W L H Qc B old wrapped low α Γ ctx ty q w r held
  let goal := programGraph wrapped (suc z) ![ctx,ty,q,w,r]
  apply optionGraphCases rootTest ![q,w,r] goal
  · intro β j Δ keep nonroot
    rw [tripleInputsRename] at nonroot
    simp only [goal,programRename,fiveInputsRename,sucRelabel,zRelabel]
    have call := renameInto held j Δ keep
    simp only [programRename,fiveInputsRename,sucRelabel,zRelabel] at call
    exact exact_ExtIntroNonRoot S K C cv tv i W L H Qc old B β Δ (ctx.relabel j) (ty.relabel j)
      (q.relabel j) (w.relabel j) (r.relabel j) call nonroot
  · intro β j Δ pred keep root
    rw [tripleInputsRename] at root
    simp only [goal,programRename,fiveInputsRename,sucRelabel,zRelabel]
    let c := ctx.relabel j
    let t := ty.relabel j
    let a := q.relabel j
    let p := w.relabel j
    let b := r.relabel j
    let there := programGraph wrapped (suc z) ![c,t,a,p,b]
    have call := renameInto held j Δ keep
    simp only [programRename,fiveInputsRename,sucRelabel,zRelabel] at call
    apply exact_OpenStrictDualRootPayloadCases C s leaf other rawBase base rawT V T B β Δ
      c t a p b there call (positiveRoot a p b pred root)
    intro γ k Θ tag arity payload fields stay known size envelope frame pack guard report
    simp only [there,programRename,fiveInputsRename,sucRelabel,zRelabel]
    have active := renameInto call k Θ stay
    simp only [programRename,fiveInputsRename,sucRelabel,zRelabel] at active
    by_cases localTag : tag ≤ 4
    · exact low γ Θ (c.relabel k) (t.relabel k) (a.relabel k) (p.relabel k) (b.relabel k)
        payload tag arity fields localTag known size active envelope frame pack guard report
    · exact exact_ExtIntroOtherRoot S K C cv tv i W L H Qc old B γ Θ
        (c.relabel k) (t.relabel k) (a.relabel k) (p.relabel k) (b.relabel k)
        tag payload fields (by omega) active frame pack

theorem exact_ChildReattachFromFiveRootsAt : ChildReattachFromFiveRootsAt := by
  intro S K C s leaf other rawBase base rawT V T cv tv i W L H Qc B old wrapped low
    α Γ ctx ty q w r d e f a child d' e' g a' _ _ held
  exact exact_RawReattachFromFiveRootsAt S K C s leaf other rawBase base rawT V T cv tv i W L H Qc B low
    α Γ ctx (NumberedWindowInternalSparsePathEnvelopeTargets.rawCons d e) f child g held

private theorem retapePayload (w actual packed : OTerm α)
    (witness : D B Γ (eqn w (rootWitnessTerm actual))) (same : D B Γ (eqn actual packed)) :
    D B Γ (eqn w (rootWitnessTerm packed)) := by
  obtain ⟨witness⟩ := witness
  obtain ⟨same⟩ := same
  exact ⟨trans witness (exact_MatrixRawConsCongruence (refl z)
    (exact_MatrixRawConsCongruence same (refl z)))⟩

theorem exact_LocalRootsFromSelectCopyAt : LocalRootsFromSelectCopyAt := by
  intro S K A c old leaf B wrapped mark lower select copy stat
    α Γ ctx ty q w r payload tag arity fields bound shape size actual envelope frame packed checked leafChecked
  by_cases isMark : tag = 0
  · subst tag
    have len : arity = 1 := by simpa [shapes] using shape
    rw [len] at size
    cases fields with
    | nil => simp at size
    | cons label tail =>
      have tailNil : tail = [] := by simpa using size
      subst tail
      have exactPayload : D B Γ (eqn payload (markPayload label)) := by
        simpa only [markPayload,numeral] using packed
      exact mark α Γ ctx ty q w r label (retapePayload w payload (markPayload label) envelope exactPayload) actual
  · by_cases isLower : tag = 1
    · subst tag
      have len : arity = 0 := by simpa [shapes] using shape
      rw [len] at size
      have noFields : fields = [] := by simpa using size
      subst fields
      have exactPayload : D B Γ (eqn payload (lowerPayload : OTerm α)) := by
        simpa only [lowerPayload,numeral,packedBody] using packed
      exact lower α Γ ctx ty q w r (retapePayload w payload lowerPayload envelope exactPayload) actual
    · by_cases isSelect : tag = 2
      · subst tag
        have len : arity = 3 := by simpa [shapes] using shape
        rw [len] at size checked
        exact select α Γ ctx ty q w r payload fields size actual envelope frame packed checked
      · by_cases isCopy : tag = 3
        · subst tag
          have len : arity = 0 := by simpa [shapes] using shape
          rw [len] at size checked
          have empty : fields = [] := by simpa using size
          subst fields
          exact copy B α Γ ctx ty q w r payload actual envelope frame packed checked
        · have isStat : tag = 4 := by omega
          subst tag
          have len : arity = 1 := by simpa [shapes] using shape
          rw [len] at size checked
          cases fields with
          | nil => simp at size
          | cons part tail =>
            have empty : tail = [] := by simpa using size
            subst tail
            exact stat α Γ ctx ty q w r payload part actual envelope frame packed checked leafChecked

#print axioms exact_RawReattachFromFiveRootsAt
#print axioms exact_ChildReattachFromFiveRootsAt
#print axioms exact_LocalRootsFromSelectCopyAt

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedBodyReattachProofV1
