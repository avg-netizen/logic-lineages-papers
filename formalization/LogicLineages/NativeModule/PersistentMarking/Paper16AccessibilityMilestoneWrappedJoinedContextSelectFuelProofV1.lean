module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextSelectFuelTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextSelectDomainsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextSelectIndexProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatRepackBoundsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelCompareProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelRowsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextPackedFuelProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageCoreProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeKeyChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalFunctionalRawRepackInverseProof

/-! Frozen target 6922977b. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextSelectFuelProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalQuotientComparisonProof (equalToNext zeroLessSuccessor)
open ID1Completion.InternalRecursionGraphExtensionSupportProof (successorOrder)
open ID1Completion.InternalSquareRootArithmeticSupportProof
  (orderLeft orderRight rightSuccessor strictTrans strictWeakTrans)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm trans congSuc)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn z suc)
open ID1Completion.InternalUnpairReverseBoundsArithmeticProof (weakTrans)
open NumberedWindowFieldAlgorithm (pack)
open NumberedWindowInternalAuxExchangeKeyChecks (exact_OpenRawConsBounds)
open NumberedWindowInternalFunctionalRawRepackInverseProof (exact_FunctionalRawRepackOfParser)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseParsedFoldSyntaxProof (positiveGraph)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open Paper16AccessibilityMilestoneCommonTupleStatRepackBoundsProofV1 (exact_OpenRepackLowerBound)
open Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelCompareProofV1 (exact_OpenStatWrappedFuelCountWeak)
open Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelRowsProofV1 (exact_OpenStatWrappedFuelZero)
open Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelTargetsV1 (wrappedFuelLoop)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput markPayload)
open Paper16AccessibilityMilestoneSharedExchangeContextPackedFuelProofV1
open Paper16AccessibilityMilestoneSharedExchangeContextPackedFuelTargetsV1
open Paper16AccessibilityMilestoneStructuralStackExchangeImageCoreProofV1 (exact_SparseConsCongruence)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andL andR)
open Paper16AccessibilityMilestoneWrappedJoinedContextSelectDomainsProofV1
open Paper16AccessibilityMilestoneWrappedJoinedContextSelectFuelTargetsV1
open Paper16AccessibilityMilestoneWrappedJoinedContextSelectIndexProofV1
open SourceComputabilityFormulaSupportProof (numeral)

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem memberBelowPack (x : OTerm α) (fields : List (OTerm α)) (mem : x ∈ fields) :
    D B Γ (ltF x (packedBody fields)) := by
  induction fields with
  | nil => simp at mem
  | cons h t ih =>
    rcases List.mem_cons.mp mem with rfl | belongs
    · exact (exact_OpenRawConsBounds B α Γ x (packedBody t)).1
    · exact strictTrans x (packedBody t) (rawCons h (packedBody t)) (ih belongs)
        (exact_OpenRawConsBounds B α Γ h (packedBody t)).2

private theorem numeralTwoSix :
    D B Γ (ltF (numeral 2 : OTerm α) (suc (numeral 6))) := by
  have three : D B Γ (ltF (numeral 2 : OTerm α) (numeral 3)) := ⟨equalToNext (refl _)⟩
  exact rightSuccessor _ _ (rightSuccessor _ _ (rightSuccessor _ _ (rightSuccessor _ _ three)))

private theorem packAtSix (w payload flag index domains n cap bound : OTerm α)
    (envelope : D B Γ (eqn w (rootWitnessTerm payload)))
    (fields : D B Γ (eqn payload (rawCons (numeral 2) (packedBody [flag,index,domains]))))
    (enough : D B Γ (ltF (numeral 6) (suc n)))
    (count : D B Γ (ltF n (suc cap)))
    (fl : D B Γ (ltF flag (suc cap)))
    (ix : D B Γ (ltF index (suc cap)))
    (ds : D B Γ (ltF domains (suc cap)))
    (loop : D B Γ (programGraph wrappedFuelLoop bound ![n,cap])) :
    D B Γ (ltF w (suc bound)) := by
  let base : OTerm α := rootWitnessTerm (markPayload (suc cap))
  let ws := [flag,index,domains]
  let physical := rawCons (numeral 2) (packedBody ws)
  let four : OTerm α := witnessWraps 4 base
  have zero := exact_OpenStatWrappedFuelZero B α Γ cap
  have floor := exact_OpenWrappedFuelFloor B α Γ z cap base zero
  have two := weakTrans (numeral 2 : OTerm α) (numeral 6) cap numeralTwoSix
    (weakTrans _ n cap enough count)
  have field (t : OTerm α) (mem : t ∈ ws) : D B Γ (ltF t (suc base)) := by
    simp only [ws,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact weakTrans _ cap base fl floor
    · exact weakTrans _ cap base ix floor
    · exact weakTrans _ cap base ds floor
  have packed := exact_OpenWrappedPackedFuel B α Γ ws (numeral 2) z cap base zero
    (weakTrans _ cap base two floor) field
  have fourRun : D B Γ (programGraph wrappedFuelLoop four ![numeral 4,cap]) := andL packed
  have inside : D B Γ (ltF physical (suc four)) := andR packed
  have outerField (t : OTerm α) (mem : t ∈ [physical]) : D B Γ (ltF t (suc four)) := by
    have same : t = physical := List.mem_singleton.mp mem
    exact same ▸ inside
  have lifted := exact_OpenWrappedPackedFuel B α Γ [physical] z (numeral 4) cap four fourRun
    ⟨zeroLessSuccessor four⟩ outerField
  let six : OTerm α := witnessWraps 2 four
  have sixRun : D B Γ (programGraph wrappedFuelLoop six ![numeral 6,cap]) := andL lifted
  have exactBound : D B Γ (ltF (rootWitnessTerm physical) (suc six)) := andR lifted
  have enlarged := exact_OpenStatWrappedFuelCountWeak B α Γ (numeral 6) n cap six bound enough sixRun loop
  have packedPayload := exact_SparseConsCongruence B α Γ payload physical z z fields ⟨refl z⟩
  have packedWitness := exact_SparseConsCongruence B α Γ z z (rawCons payload z) (rawCons physical z)
    ⟨refl z⟩ packedPayload
  obtain ⟨same⟩ := envelope
  obtain ⟨opened⟩ := packedWitness
  obtain ⟨ready⟩ := weakTrans (rootWitnessTerm physical) six bound exactBound enlarged
  exact ⟨orderLeft (suc bound) (symm (trans same opened)) ready⟩

theorem exact_OpenContextSelectFuel : OpenContextSelectFuel := by
  intro B α Γ q w r payload f ann label bs es flag index domainTape code tail picked n cap bound
    extra domains τ envelope fields numbered smallFlag parsed dropped domainEq result qN rN nCap loop
  let node := labelOutput f ann (suc label) bs es
  let args := if extra then es else bs
  let rawFields := [f,ann,suc label,bs,es]
  have position : args ∈ rawFields := by cases extra <;> simp [args,rawFields]
  have shape : D B Γ (positiveGraph args code) := parsed
  have codeUnder := exact_OpenRepackLowerBound B α Γ args code (exact_FunctionalRawRepackOfParser args code shape)
  have argsBelow : D B Γ (ltF args node) :=
    strictTrans args (packedBody rawFields) node (memberBelowPack args rawFields position)
      (exact_OpenRawConsBounds B α Γ (numeral 5) (packedBody rawFields)).2
  have tagBelow : D B Γ (ltF (numeral 5) node) :=
    (exact_OpenRawConsBounds B α Γ (numeral 5) (packedBody rawFields)).1
  obtain ⟨shapeEq⟩ := numbered
  obtain ⟨argsBound⟩ := argsBelow
  obtain ⟨tagBound⟩ := tagBelow
  have rawBound : D B Γ (ltF args q) := ⟨orderRight args (symm shapeEq) argsBound⟩
  have qFloor : D B Γ (ltF (numeral 5) q) := ⟨orderRight _ (symm shapeEq) tagBound⟩
  have enough := weakTrans (numeral 6 : OTerm α) q n (successorOrder _ _ qFloor) qN
  have indexSmall := exact_OpenSelectDropIndexBound B α Γ index code tail dropped
  have indexQ := strictTrans index args q (strictWeakTrans index code args indexSmall codeUnder) rawBound
  have indexCap := weakTrans index q cap (rightSuccessor index q indexQ) (weakTrans q n cap qN nCap)
  have domainSmall := exact_OpenSelectPrefixDomainsBound B α Γ f label bs es picked τ domains
  obtain ⟨d⟩ := domainEq
  obtain ⟨res⟩ := result
  obtain ⟨domainBound⟩ := domainSmall
  have domainR : D B Γ (ltF domainTape (suc r)) :=
    ⟨orderRight domainTape (congSuc (symm res)) (orderLeft _ (symm d) domainBound)⟩
  have domainCap := weakTrans domainTape r cap domainR (weakTrans r n cap rN nCap)
  have twoCap := weakTrans (numeral 2 : OTerm α) (numeral 6) cap numeralTwoSix
    (weakTrans _ n cap enough nCap)
  have flagCap := rightSuccessor flag cap (strictWeakTrans flag (numeral 2) cap smallFlag twoCap)
  exact packAtSix w payload flag index domainTape n cap bound envelope fields enough nCap flagCap indexCap domainCap loop

#print axioms exact_OpenContextSelectFuel

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextSelectFuelProofV1
