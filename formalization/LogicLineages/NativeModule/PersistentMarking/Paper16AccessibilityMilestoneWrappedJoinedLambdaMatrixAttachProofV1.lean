module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedLambdaMatrixContextTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleLambdaOwnForwardProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedRawDispatchProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepExtProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangePackedCongruenceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalQuotientComparisonProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLambdaChildRawRebuildProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenRowsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof

/-! Frozen target SHA-256 2f018948b5bb2c131837d79f0f090b23e53168f8084636c87291681c3aa25890. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedLambdaMatrixAttachProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalBetaTotalityProof (disjunctionElimination)
open ID1Completion.InternalQuotientComparisonProof (orLeft orRight)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm trans)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalFreshProbeDispatchOriginalWindowTargets (sourceWindow)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH)
open NumberedWindowInternalLiteralAtomicTickNumericProof (atomicRoot)
open NumberedWindowInternalLiteralAuxRootLeaf (leafAtAuxiliary)
open NumberedWindowInternalLiteralLambdaChildRawRebuildProof (exact_OpenRebuildLambdaChildRaw)
open NumberedWindowInternalLiteralLambdaContextOwnRunProof (fullLambdaFallback)
open NumberedWindowInternalLiteralLambdaFrameProof (lambdaWitnessTerm)
open NumberedWindowInternalLiteralRootDispatchNumericProof (root)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (exact_OpenLiteralOtherTag)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelope (nodeGood)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof (onTape)
open NumberedWindowInternalSparseRawRun (ownRun)
open NumberedWindowInternalSparseRawTick (rootTest)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneCommonTupleLambdaOwnForwardProofV1 (exact_OpenLambdaOwnForward)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedRawDispatchProofV1 (exact_OpenTypedStrictDualRawReports)
open Paper16AccessibilityMilestoneConstructorStepExtProofV1 (exact_ExtErase exact_ExtIntroNonRoot)
open Paper16AccessibilityMilestoneConstructorStepExtTargetsV1 (constructorExt)
open Paper16AccessibilityMilestoneSharedExchangeRootMatrixDispatchTargetsV1 (rootMatrixResult)
open Paper16AccessibilityMilestoneStructuralStackExchangePackedCongruenceProofV1 (exact_PackedEndpointCongruence)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andL andR hyp wk)
open Paper16AccessibilityMilestoneWrappedJoinedLambdaMatrixContextTargetsV1

attribute [local irreducible] programGraph constructorExt

theorem exact_OpenActualLambdaMatrixAttach : OpenActualLambdaMatrixAttach := by
  intro S K F Decl DA R TV HV fallback leaf Qr s Pl Tg base V Va baseM Q C Ann other old
    A rawEq B α Γ strict ctx ty binder cod left right ma mb cert leftQ rightQ leftEq rightEq outcome
  let fresh := lambdaWitnessTerm cert
  let child := programGraph A.raw (suc z) ![rawCons binder ctx,cod,ma,cert,mb]
  let parent := programGraph A.raw (suc z) ![ctx,ty,left,fresh,right]
  have lift (Δ : List (Formula α)) (keep : ∀ p ∈ Γ, p ∈ Δ) (held : D B Δ child) : D B Δ parent := by
    let H := chosenH A.probes (sourceWindow K)
    have selected : D B Δ (programGraph (constructorExt S K C A.contextGuard A.typeGuard A.scalar Q A.least H Qr old)
        (suc z) ![rawCons binder ctx,cod,ma,cert,mb]) := by
      rw [← rawEq]
      exact held
    have oldChild := exact_ExtErase S K C A.contextGuard A.typeGuard A.scalar Q A.least H Qr old B α Δ
      (rawCons binder ctx) cod ma cert mb selected
    have read := exact_OpenTypedStrictDualRawReports C s leaf Ann base base Tg Va Tg
      B α Δ (rawCons binder ctx) cod ma cert mb oldChild
    let P := atomicRoot (root (leafAtAuxiliary leaf))
    have childOwn : D B Δ (bit (ownRun P (fullLambdaFallback other)) ![ma,cert,mb]) := andL (andL read)
    have literalOwn := exact_OpenLambdaOwnForward P other B α Δ binder ma cert mb z childOwn
    have parentOwn := inputsTransport (ownRun P (fullLambdaFallback other)) (suc z)
      ![lambdaTerm binder ma,fresh,lambdaTerm binder mb] ![left,fresh,right]
      (fun i => Fin.cases ((leftEq.map (Derivation.weakening keep)).map symm)
        (Fin.cases ⟨refl fresh⟩
          (Fin.cases ((rightEq.map (Derivation.weakening keep)).map symm) (fun k => Fin.elim0 k))) i) literalOwn
    have inherited := exact_OpenRebuildLambdaChildRaw s base Tg V TV baseM leaf other ctx ty left fresh right
      (leftQ.map (Derivation.weakening keep)) (rightQ.map (Derivation.weakening keep)) parentOwn
    let tape : Fin 3 → OTerm α := ![left,fresh,right]
    have notRoot : D B Δ (programGraph rootTest z tape) :=
      onTape (nodeGood (literal 1 0) 1) 1 z tape (exact_OpenLiteralOtherTag 0 1 1 [cert] (by decide))
    change D B Δ (programGraph A.raw (suc z) ![ctx,ty,left,fresh,right])
    rw [rawEq]
    exact exact_ExtIntroNonRoot S K C A.contextGuard A.typeGuard A.scalar Q A.least H Qr old
      B α Δ ctx ty left fresh right inherited notRoot
  cases strict with
  | true => exact lift Γ (fun _ h => h) outcome
  | false =>
    change D B Γ (eqn ma mb ⊔ child) at outcome
    change D B Γ (eqn left right ⊔ parent)
    let equal := eqn ma mb
    have first : D B (equal :: Γ) (eqn left right ⊔ parent) := by
      have m : D B (equal :: Γ) (eqn ma mb) := hyp
      have same : D B (equal :: Γ) (eqn (lambdaTerm binder ma) (lambdaTerm binder mb)) :=
        exact_PackedEndpointCongruence B α (equal :: Γ) 2 [binder,ma] [binder,mb]
          (.cons ⟨refl binder⟩ (.cons m .nil))
      obtain ⟨beginning⟩ := wk (g := equal) leftEq
      obtain ⟨ending⟩ := wk (g := equal) rightEq
      obtain ⟨body⟩ := same
      exact ⟨orLeft (trans beginning (trans body (symm ending)))⟩
    have second : D B (child :: Γ) (eqn left right ⊔ parent) := by
      obtain ⟨held⟩ := lift (child :: Γ) (fun _ h => List.mem_cons_of_mem _ h) hyp
      exact ⟨orRight held⟩
    obtain ⟨both⟩ := outcome
    obtain ⟨a⟩ := first
    obtain ⟨b⟩ := second
    exact ⟨disjunctionElimination both
      (Derivation.implicationIntroduction a) (Derivation.implicationIntroduction b)⟩

#print axioms exact_OpenActualLambdaMatrixAttach

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedLambdaMatrixAttachProofV1
