module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaActualReplayTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepExtProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedRootCasesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangePackedCongruenceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectPreparedWitnessProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralBetaLeafShapeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralBetaLeafSyntaxSupplierProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralFunctionGuardFieldsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawRunRootTapeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.GuardedSourceSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaActualRootReadProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open ID1Completion.InternalAcceptance (branch conjunction)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchElim successorBranchElim)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionRecover)
open ID1Completion.InternalControlGraphSupportProof (programRename valueUnique compositionValue projectionValue)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm trans sucNeZeroApply)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z sucRelabel zRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH)
open NumberedWindowInternalFreshProbeProof (optionGraphCases)
open NumberedWindowInternalLiteralAtomicRawGuardProof (guardedRaw)
open NumberedWindowInternalLiteralAuxFallback (sourceIsAux)
open NumberedWindowInternalLiteralAuxRootLeaf (leafAtAuxiliary functionLambdaHeader)
open NumberedWindowInternalLiteralBetaLeafProof (withBetaLeaf literalBetaLeaf)
open NumberedWindowInternalLiteralBetaLeafOpenProof (rawLambdaTerm)
open NumberedWindowInternalLiteralBetaLeafShapeProof (exact_OpenInstalledBetaLeafShape)
open NumberedWindowInternalLiteralBetaLeafSyntaxSupplierProof (exact_OpenBetaLeafArgumentSyntax)
open NumberedWindowInternalLiteralFunctionGuardFieldsProof (moveBit)
open NumberedWindowInternalLiteralLambdaFrameProof (lambdaFallback)
open NumberedWindowInternalLiteralRootDispatchNumericProof (guard)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (exact_OpenLiteralOtherTag)
open NumberedWindowInternalLiteralStrictDualChildProof (strictDualRaw)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparsePathEnvelope (nodeGood)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot)
open NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof (onTape)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open NumberedWindowInternalSparseRawRunRootTapeProof (rootReports)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open Paper16AccessibilityMilestoneBetaTargetProgramRootTargetsV2 (betaPayload)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawInstallationTargetsV1 (typedStrictDualRaw)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFramesTargetsV1 (typedConstructorFrames)
open Paper16AccessibilityMilestoneConstructorStepExtProofV1 (exact_ExtErase)
open Paper16AccessibilityMilestoneSharedExchangeBetaActualReplayTargetsV2
open Paper16AccessibilityMilestoneSharedExchangeSelectPreparedWitnessProofV1 (selectWitnessRename)
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headFrontLeaf headOther)
open Paper16AccessibilityMilestoneStructuralStackExchangePackedCongruenceProofV1 (exact_PackedEndpointCongruence)
open Paper16AccessibilityMilestoneWrappedJoinedRootCasesProofV1 (exact_OpenStrictDualRootPayloadCases)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α β : Type} {Γ : List (Formula α)}

theorem betaWitnessRename (j : α → β) :
    (rootWitnessTerm betaPayload : OTerm α).relabel j = (rootWitnessTerm betaPayload : OTerm β) := by
  simp only [selectWitnessRename,betaPayload,rawConsRename,numeralRename,zRelabel]

private theorem eraseAuxBeta (leaf : Nat → Program 3) (xs : Fin 3 → OTerm α)
    (held : D B Γ (bit (leafAtAuxiliary leaf 6) xs)) : D B Γ (bit (leaf 6) xs) := by
  let branchBeta := conjunction (leaf 6) functionLambdaHeader
  let p := branch sourceIsAux (leaf 6) branchBeta
  change D B Γ (bit p xs) at held
  apply optionGraphCases sourceIsAux xs
  · intro β j Δ keep no
    simp only [bit,programRename,sucRelabel,zRelabel]
    have moved := renameInto held j Δ keep
    simp only [bit,programRename,sucRelabel,zRelabel] at moved
    exact zeroBranchElim sourceIsAux (leaf 6) branchBeta (suc z) (fun i => (xs i).relabel j) no moved
  · intro β j Δ k keep yes
    simp only [bit,programRename,sucRelabel,zRelabel]
    have moved := renameInto held j Δ keep
    simp only [bit,programRename,sucRelabel,zRelabel] at moved
    have selected := successorBranchElim sourceIsAux (leaf 6) branchBeta (suc z) k
      (fun i => (xs i).relabel j) yes moved
    exact (conjunctionRecover (leaf 6) functionLambdaHeader _ selected).map Derivation.conjunctionLeft

private theorem retapePayload (P : Program 3) (q payload r : OTerm α)
    (eq : D B Γ (eqn payload betaPayload)) (held : D B Γ (bit P ![q,payload,r])) :
    D B Γ (bit P ![q,betaPayload,r]) :=
  inputsTransport P (suc z) ![q,payload,r] ![q,betaPayload,r]
    (fun i => Fin.cases ⟨refl q⟩ (Fin.cases eq (Fin.cases ⟨refl r⟩ (fun n => Fin.elim0 n))) i) held

private theorem badTag (tag arity : Nat) (q r : OTerm α) (other : tag ≠ 6)
    (held : D B Γ (bit (guard tag arity) ![q,betaPayload,r])) : D B Γ (⊥ : Formula α) := by
  let xs : Fin 3 → OTerm α := ![q,betaPayload,r]
  have node : D B Γ (unary (nodeGood (literal 1 tag) arity) z betaPayload) :=
    exact_OpenLiteralOtherTag tag 6 arity [] (Ne.symm other)
  have zero : D B Γ (programGraph (guard tag arity) z xs) := by
    apply compositionValue (nodeGood (literal 1 tag) arity) ![.projection 1] z xs ![betaPayload] node
    intro i
    obtain rfl := Fin.eq_zero i
    exact projectionValue 1 xs
  exact (valueUnique (guard tag arity) (suc z) z xs held zero).map sucNeZeroApply

private theorem literalSource (q dom cod fn inner bind body : OTerm α)
    (source : D B Γ (eqn q (auxiliaryTerm dom cod fn inner)))
    (shape : D B Γ (eqn fn (rawLambdaTerm bind body))) (binder : D B Γ (eqn dom bind)) :
    D B Γ (eqn q (auxiliaryTerm dom cod (lambdaTerm dom body) inner)) := by
  have same : D B Γ (eqn (rawLambdaTerm bind body) (lambdaTerm dom body)) :=
    exact_PackedEndpointCongruence B α Γ 2 [bind,body] [dom,body] (.cons (binder.map symm) (.cons ⟨refl _⟩ .nil))
  obtain ⟨a⟩ := shape
  obtain ⟨b⟩ := same
  have term : D B Γ (eqn (auxiliaryTerm dom cod fn inner) (auxiliaryTerm dom cod (lambdaTerm dom body) inner)) :=
    exact_PackedEndpointCongruence B α Γ 6 [dom,cod,fn,inner] [dom,cod,lambdaTerm dom body,inner]
      (.cons ⟨refl _⟩ (.cons ⟨refl _⟩ (.cons ⟨trans a b⟩ (.cons ⟨refl _⟩ .nil))))
  obtain ⟨c⟩ := source
  obtain ⟨d⟩ := term
  exact ⟨trans c d⟩

set_option maxHeartbeats 490000 in
theorem exact_OpenActualBetaRootRead : OpenActualBetaRootRead := by
  intro S K W A F Decl DA R TV HV fallback Qrow leaves s P V Va Ann U Tg base baseM C Q front leaf old
    decl headers rawEq B α Γ ctx ty q w r goal cert accepted use
  let other := lambdaFallback (headOther (typedConstructorFrames Ann))
  let wit : OTerm α := rootWitnessTerm betaPayload
  have held := accepted
  rw [rawEq] at held
  have oldRun : D B Γ (programGraph old (suc z) ![ctx,ty,q,w,r]) :=
    exact_ExtErase S K C A.contextGuard A.typeGuard A.scalar Q A.least (chosenH A.probes W) Qrow old B α Γ
      ctx ty q w r held
  have live : D B Γ (programGraph old (suc z) ![ctx,ty,q,wit,r]) :=
    inputsTransport old (suc z) ![ctx,ty,q,w,r] ![ctx,ty,q,wit,r]
      (fun i => Fin.cases ⟨refl ctx⟩ (Fin.cases ⟨refl ty⟩ (Fin.cases ⟨refl q⟩
        (Fin.cases cert (Fin.cases ⟨refl r⟩ (fun n => Fin.elim0 n))))) i) oldRun
  have root := (rootReports (body:=B) (Γ:=Γ) q betaPayload r).1
  refine exact_OpenStrictDualRootPayloadCases C s leaf other base base Tg Va Tg B α Γ ctx ty q wit r goal ?_ root ?_
  · simpa only [old,typedStrictDualRaw] using live
  · intro β j Δ tag arity payload fields keep _ _ _ chosen _ guardOK checked
    let a := q.relabel j
    let b := r.relabel j
    let pw : OTerm β := rootWitnessTerm betaPayload
    have fieldRead : D B Δ (programGraph (frameSlot 0 1) payload ![a,pw,b]) := by
      simpa only [wit,betaWitnessRename,a,pw,b] using chosen
    have nominal := (rootReports (body:=B) (Γ:=Δ) a betaPayload b).2
    have ep := valueUnique (frameSlot 0 1) payload betaPayload ![a,pw,b] fieldRead nominal
    by_cases atTag : tag = 6
    · subst tag
      have picked := eraseAuxBeta leaf ![a,betaPayload,b]
        (retapePayload (leafAtAuxiliary leaf 6) a payload b ep checked)
      have literal := (conjunctionRecover (guard 6 0) (literalBetaLeaf Va U) ![a,betaPayload,b]
        (by simpa only [leaf,withBetaLeaf,if_pos rfl,if_true] using picked)).map Derivation.conjunctionRight
      refine exact_OpenInstalledBetaLeafShape Va U (headFrontLeaf front) a betaPayload b (goal.relabel j) picked ?_
      intro γ k Θ dom cod fn inside bind body stay src fnEq bindEq positive
      let ren := k ∘ j
      have scope (φ : Formula α) (mem : φ ∈ Γ) : φ.relabel ren ∈ Θ := by
        simpa only [ren,formulaRelabelComposition] using stay _ (keep φ mem)
      have bare : D B Θ (bit (literalBetaLeaf Va U) ![a.relabel k,betaPayload,b.relabel k]) := by
        simpa only [betaPayload,rawConsRename,numeralRename,zRelabel] using
          moveBit _ a betaPayload b k Θ stay literal
      have seen := (exact_OpenBetaLeafArgumentSyntax V TV U (a.relabel k) betaPayload (b.relabel k)
        dom cod fn inside bind body bare src fnEq).1
      have source := literalSource (a.relabel k) dom cod fn inside bind body src fnEq bindEq
      rw [formulaRelabelComposition]
      exact use γ ren Θ dom cod inside body scope
        (by simpa only [a,ren,Term.relabel_relabel] using source) seen
        (by simpa only [b,ren,Term.relabel_relabel] using positive)
    · exact (badTag tag arity a b atTag (retapePayload (guard tag arity) a payload b ep guardOK)).map
        Derivation.explosion

#print axioms betaWitnessRename
#print axioms exact_OpenActualBetaRootRead

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaActualRootReadProofV1
