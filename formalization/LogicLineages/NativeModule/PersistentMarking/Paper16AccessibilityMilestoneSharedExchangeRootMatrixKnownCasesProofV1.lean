module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeRootMatrixKnownCasesTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeRootMatrixDispatchScopeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaActualReplayProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBottomActualMatrixCasesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBottomActualFreeReplayProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeCopyActualReplayProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsActualReplayProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeLabelActualReplayProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectActualReplayProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepExtProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeRootMatrixKnownCasesProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open ID1Completion.SourcePresentation (sourceBody)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalFreshProbeDispatchOriginalWindowTargets (sourceWindow)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH)
open NumberedWindowInternalLiteralRootDispatchNumericProof (shapes)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open Paper16AccessibilityMilestoneBetaTargetProgramRootTargetsV2 (betaPayload)
open Paper16AccessibilityMilestoneCommonTupleBottomFrontTargetsV3 (bottomPayload)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawInstallationTargetsV1 (typedStrictDualRaw)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (markPayload lowerPayload)
open Paper16AccessibilityMilestoneConstructorStepExtTargetsV1 (constructorExt)
open Paper16AccessibilityMilestoneConstructorStepExtProofV1 (exact_ExtErase)
open Paper16AccessibilityMilestoneSharedExchangeBetaActualReplayProofV1 (exact_OpenActualBetaMatrixReplay)
open Paper16AccessibilityMilestoneSharedExchangeBottomActualMatrixCasesProofV1 (exact_OpenActualBottomMatrixCases)
open Paper16AccessibilityMilestoneSharedExchangeBottomActualFreeReplayProofV1 (exact_OpenActualFreeBottomMatrixReplay)
open Paper16AccessibilityMilestoneSharedExchangeCopyActualReplayProofV1 (exact_OpenActualCopyMatrixReplay)
open Paper16AccessibilityMilestoneSharedExchangeFAbsActualReplayProofV1 (exact_OpenActualFAbsMatrixReplay)
open Paper16AccessibilityMilestoneSharedExchangeLabelActualReplayProofV1 (exact_OpenActualLabelMatrixReplay)
open Paper16AccessibilityMilestoneSharedExchangeRootMatrixDispatchScopeProofV1
open Paper16AccessibilityMilestoneSharedExchangeRootMatrixDispatchTargetsV1
open Paper16AccessibilityMilestoneSharedExchangeRootMatrixKnownCasesTargetsV1
open Paper16AccessibilityMilestoneSharedExchangeSelectActualReplayProofV1 (exact_OpenActualSelectMatrixReplay)
open Paper16AccessibilityMilestoneSharedExchangeTransparentCopyTargetsV1 (copyPayload)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1 (exchangeImageUnaryTape)
open SourceComputabilityFormulaSupportProof (numeral)

attribute [local irreducible] programGraph typedStrictDualRaw constructorExt

private theorem oneField {α : Type} (fields : List (OTerm α)) (len : fields.length = 1) :
    ∃ a, fields = [a] := by
  cases fields with
  | nil => simp at len
  | cons a tail =>
    have empty : tail = [] := by simpa using len
    exact ⟨a,by rw [empty]⟩

private theorem threeFields {α : Type} (fields : List (OTerm α)) (len : fields.length = 3) :
    ∃ a b c, fields = [a,b,c] := by
  rcases fields with _ | ⟨a,_ | ⟨b,_ | ⟨c,tail⟩⟩⟩
  · simp at len
  · simp at len
  · simp at len
  · have empty : tail = [] := by simpa using len
    exact ⟨a,b,c,by rw [empty]⟩

set_option Elab.async false in
set_option maxHeartbeats 600000 in
theorem exact_OpenActualRootMatrixKnownCases : OpenActualRootMatrixKnownCases := by
  intro S K A F Decl DA R TV HV fallback copyOrigin selectOrigin s P Tg base V Va Ann H M Pex X
    baseM C Q Base L U cv i Qc leaves leaf old declaration headers tag0 tag1 tag3 tag5 tag7
    ctxEq tyEq leastEq scalarEq rawEq copyRoot selectRoot stat
    fuel strict α Γ arg depth src dst ty q w r left right payload tag arity fields B shape len
    witness payloadEq leafOK mode tape
  let W := sourceWindow K
  let h := chosenH A.probes W
  have wrapped := tape.source
  rw [rawEq] at wrapped
  have prior : D B Γ (programGraph old (suc z) ![src,ty,q,w,r]) :=
    exact_ExtErase S K C A.contextGuard A.typeGuard A.scalar Q A.least h Qc old B α Γ src ty q w r wrapped
  have plain : A.raw = constructorExt S K C cv TV i Q L h Qc old := by
    simpa only [ctxEq,tyEq,leastEq,scalarEq] using rawEq
  have fixedWitness := rootReplayWitness w payload (rawCons (numeral tag) (packedBody fields)) witness payloadEq
  have forward (v : OTerm α) (cert : D B Γ (eqn w v))
      (accepted : D B Γ (programGraph A.raw (suc z) ![dst,ty,left,v,right])) :
      D B Γ (rootMatrixResult strict A.raw dst ty left w right) :=
    acceptRootReplay strict A.raw dst ty left w right
      (retapeRootReplay A.raw dst ty left v w right (cert.map symm) accepted)
  simp only [shapes,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at shape
  rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · obtain ⟨stamp,rfl⟩ := oneField fields len
    let v : OTerm α := rootWitnessTerm (markPayload stamp)
    have cert : D B Γ (eqn w v) := fixedWitness
    apply forward v cert
    rw [plain]
    exact (exact_OpenActualLabelMatrixReplay S K F Decl DA R TV HV fallback selectOrigin leaves h
      declaration headers tag0 tag1 M B α Γ arg depth src dst ty q w r left right stamp
      prior tape.leftColumn tape.rightColumn tape.leftWindow tape.rightWindow).1 cert
  · have nil : fields = [] := List.length_eq_zero_iff.mp len
    subst fields
    let v : OTerm α := rootWitnessTerm lowerPayload
    have cert : D B Γ (eqn w v) := fixedWitness
    apply forward v cert
    rw [plain]
    exact (exact_OpenActualLabelMatrixReplay S K F Decl DA R TV HV fallback selectOrigin leaves h
      declaration headers tag0 tag1 M B α Γ arg depth src dst ty q w r left right z
      prior tape.leftColumn tape.rightColumn tape.leftWindow tape.rightWindow).2 cert
  · obtain ⟨flag,index,types,rfl⟩ := threeFields fields len
    let v := rootWitnessTerm (rawCons (numeral 2) (packedBody [flag,index,types]))
    apply forward v fixedWitness
    exact exact_OpenActualSelectMatrixReplay S K F Decl DA R TV HV fallback selectOrigin declaration headers
      A fuel (selectRoot fuel) M α Γ arg depth src dst ty q w r left right flag index types
      tape.sourceWindow fixedWitness prior tape.leftColumn tape.rightColumn tape.leftWindow tape.rightWindow
  · have nil : fields = [] := List.length_eq_zero_iff.mp len
    subst fields
    let v : OTerm α := rootWitnessTerm copyPayload
    have cert : D B Γ (eqn w v) := fixedWitness
    apply forward v cert
    exact exact_OpenActualCopyMatrixReplay S K F Decl DA R TV HV fallback copyOrigin leaves A.raw
      headers tag3 copyRoot M B α Γ arg depth src dst ty q w r left right
      tape.sourceWindow tape.leftWindow tape.rightWindow cert prior tape.leftColumn tape.rightColumn
  · obtain ⟨index,rfl⟩ := oneField fields len
    exact stat fuel strict α Γ arg depth src dst ty q w r left right index fixedWitness mode tape
  · have nil : fields = [] := List.length_eq_zero_iff.mp len
    subst fields
    apply acceptRootReplay strict A.raw dst ty left w right
    exact exact_OpenActualFAbsMatrixReplay S K W A F Decl DA R TV HV fallback Qc leaves selectOrigin
      declaration headers tag5 rawEq fuel α Γ src dst ty arg depth q w r left right fixedWitness
      tape.source tape.argument tape.leftColumn tape.rightColumn tape.leftWindow tape.rightWindow
  · have nil : fields = [] := List.length_eq_zero_iff.mp len
    subst fields
    have cert : D B Γ (eqn w (rootWitnessTerm betaPayload)) := fixedWitness
    apply acceptRootReplay strict A.raw dst ty left w right
    exact exact_OpenActualBetaMatrixReplay S K W A F Decl DA R TV HV fallback Qc leaves declaration headers rawEq
      fuel α Γ src dst ty arg depth q w r left right cert tape.source tape.argument tape.leftColumn
      tape.rightColumn tape.leftWindow tape.rightWindow
  · have nil : fields = [] := List.length_eq_zero_iff.mp len
    subst fields
    let v : OTerm α := rootWitnessTerm bottomPayload
    have cert : D B Γ (eqn w v) := fixedWitness
    cases strict with
    | false =>
      apply retapeEitherRootReplay A.raw dst ty left v w right (cert.map symm)
      exact exact_OpenActualBottomMatrixCases S K W A F Decl DA R TV HV fallback Qc leaves selectOrigin
        headers tag7 rawEq B α Γ src dst ty arg depth q payload r left right
        tape.sourceWindow leafOK tape.rightColumn tape.leftWindow tape.rightWindow
    | true =>
      obtain ⟨dom,name,argEq⟩ := mode
      let inserted := namedTerm 0 dom name
      have seed : D B Γ (unary Va (suc z) inserted) :=
        exchangeImageUnaryTape Va arg inserted (suc z) argEq tape.argument
      have l := retapeRootMatrixArg M arg inserted depth q left argEq tape.leftColumn
      have r' := retapeRootMatrixArg M arg inserted depth r right argEq tape.rightColumn
      apply forward v cert
      exact exact_OpenActualFreeBottomMatrixReplay S K W A F Decl DA R TV HV fallback Qc leaves selectOrigin
        headers tag7 rawEq B α Γ src dst ty dom name depth q payload r left right seed
        tape.sourceWindow leafOK l r' tape.leftWindow tape.rightWindow

#print axioms exact_OpenActualRootMatrixKnownCases

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeRootMatrixKnownCasesProofV1
