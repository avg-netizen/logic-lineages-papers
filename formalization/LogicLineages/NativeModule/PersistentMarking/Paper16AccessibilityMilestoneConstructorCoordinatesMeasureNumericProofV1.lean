module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasureTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAnnotationNumericProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverLambdaMeasureRowNumericProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverHeaderFieldsNumericProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationStepPeelEvaluationSupportProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNumberedMeasureCombineNumericProof
import LogicLineages.PersistentMarking.NumberedWindowInternalChosenAuxMeasureCombineNumericProof
import LogicLineages.PersistentMarking.NumberedWindowRawExchangeVerticesBoundsTableProof
import LogicLineages.PersistentMarking.NumberedWindowRawExchangeVerticesCodecProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAuxGuardNumericProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldCellEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeCellEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserTableEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairEvaluationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceCalibrationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestEvaluationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPairingEvaluationProof

/-! Frozen target SHA-256 `49316620c0562a6ac63580fe84f8d321b1fbda9525e07f8322acc795fa6429e0`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasureNumericProofV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion
open InternalAcceptance (branch constantZero)
open InternalApplicationStepPeelEvaluationSupportProof (conjunctionEvaluation)
open InternalAcceptanceCalibrationProof (evalBranch)
open InternalEqualityTestEvaluationProof (vectorOne vectorTwo vectorThree)
open InternalPairingEvaluationProof (exactPairingEvaluation)
open NumberedWindowCoverBoundsAlgorithm (bounds table termMeasure argsNext)
open NumberedWindowFieldAlgorithm (unpackNode)
open NumberedWindowInternalAuxExchangeMemoStepTargets (currentKey unaryAfter binaryAfter)
open NumberedWindowInternalAuxMeasureMemoTargets (combine auxiliaryMeasure readMeasure)
open NumberedWindowInternalChosenAuxMeasureCombine (chosenCombine)
open NumberedWindowInternalChosenAuxMeasureCombineNumericProof (exact_ChosenAuxMeasureCombine)
open NumberedWindowInternalCoverLambdaMeasureRowTargets (lambdaBump)
open NumberedWindowInternalCoverHeaderFieldsNumericProof (exact_CoverHeaderUnpackNode)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalCoverLambdaMeasureRowNumericProof (exact_CoverLambdaBumpCalibration)
open NumberedWindowInternalCoverNumberedMeasureCombineTargets (numberedJoin)
open NumberedWindowInternalCoverNumberedMeasureCombineNumericProof (exact_CoverNumberedJoin)
open NumberedWindowInternalFactoredCoverTargets (TermMeasureCalibrated)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeDispatchProgramControlProof (literalEvaluation)
open NumberedWindowInternalLiteralAuxGuardNumericProof (fieldBelow)
open NumberedWindowInternalSparseFieldCell (cellGood cellHead cellTail chosenCell)
open NumberedWindowInternalSparseFieldCellEvaluationProof (allInput)
open NumberedWindowInternalSparseFieldParser (scratchTable scratchRow)
open NumberedWindowInternalSparseFieldParserTableEvaluationProof (rowZero rowSucc)
open NumberedWindowInternalSparsePair (fieldCons)
open NumberedWindowInternalSparsePairEvaluationProof (consValue)
open NumberedWindowInternalSparsePathEnvelope (run field nodeGood)
open NumberedWindowInternalSparsePathEnvelopeCellEvaluationProof
  (cellAt flagOfCell noFlagOfNone headTailOfCell)
open NumberedWindowInternalSparseDecode (good)
open NumberedWindowPairAlgorithm (pair)
open NumberedWindowRawExchangeVerticesBoundsTableProof (previous termBounds)
open NumberedWindowRawExchangeVerticesCodecProof (decoded)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1
  (rawConstructorRows typeAtChild listAtChild annotationBase)
open Paper16AccessibilityMilestoneStructuralStackAnnotationNumericProofV1
  (unaryValue binaryValue keyValue fieldValue priorRawValue applyValue)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureTargetsV1

private def MeasuredHeaderHit (tag arity raw : Nat) : Prop :=
  ∃ fields, unpackNode raw = some (tag,fields) ∧ fields.length = arity

private theorem measuredHeaderBranch (tag arity i old : Nat) (ps : List.Vector Nat 2)
    (before after : Program 4) :
    let xs := i ::ᵥ old ::ᵥ ps
    letI := Classical.propDecidable
    evaluate (branch (unaryAfter (header tag arity) currentKey) before after) xs =
      if MeasuredHeaderHit tag arity (i+1) then evaluate after xs else evaluate before xs := by
  intro xs
  classical
  rw [evalBranch,unaryValue,keyValue]
  have bits : run (header tag arity) (i+1) = 0 ∨ run (header tag arity) (i+1) = 1 := by
    unfold run header nodeGood
    rw [conjunctionEvaluation]
    split <;> simp
  have source := exact_CoverHeaderUnpackNode tag arity (i+1)
  by_cases h : MeasuredHeaderHit tag arity (i+1)
  · rw [if_pos h,source.mpr h,if_neg (by decide : (1 : Nat) ≠ 0)]
  · have zero := bits.resolve_right (fun yes => h (source.mp yes))
    rw [if_neg h,if_pos zero]

private theorem storedFieldBelow {i tag : Nat} {fs : List Nat} (seen : unpackNode (i+1) = some (tag,fs))
    (j : Nat) (located : j < fs.length) : fs.getD j 0 < i+1 := by
  apply fieldBelow seen
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem located,Option.getD_some]
  exact List.getElem_mem located

private theorem readMeasureHead (q : Nat) :
    run cellHead (measureCode q) = Encodable.encode (bounds q).1 :=
  (headTailOfCell (cellAt (Encodable.encode (bounds q).1) (Encodable.encode (bounds q).2))).1

private theorem readMeasureTail (q : Nat) :
    run cellTail (measureCode q) = Encodable.encode (bounds q).2 :=
  (headTailOfCell (cellAt (Encodable.encode (bounds q).1) (Encodable.encode (bounds q).2))).2

private theorem termColumn (F : Program 1) (child : Program 4) (i q : Nat)
    (ps : List.Vector Nat 2)
    (read : evaluate child
      (i ::ᵥ evaluate (scratchTable annotationBase (measureStage F)) (i ::ᵥ ps) ::ᵥ ps) = q)
    (before : q ≤ i)
    (earlier : evaluate (scratchRow annotationBase (measureStage F)) (q ::ᵥ ps) = measureCode q) :
    evaluate (typeAtChild child)
      (i ::ᵥ evaluate (scratchTable annotationBase (measureStage F)) (i ::ᵥ ps) ::ᵥ ps) =
        Encodable.encode (bounds q).1 := by
  rw [typeAtChild,unaryValue,priorRawValue (measureStage F) child annotationBase i q ps read before,earlier]
  exact readMeasureHead q

private theorem argsColumn (F : Program 1) (child : Program 4) (i q : Nat)
    (ps : List.Vector Nat 2)
    (read : evaluate child
      (i ::ᵥ evaluate (scratchTable annotationBase (measureStage F)) (i ::ᵥ ps) ::ᵥ ps) = q)
    (before : q ≤ i)
    (earlier : evaluate (scratchRow annotationBase (measureStage F)) (q ::ᵥ ps) = measureCode q) :
    evaluate (listAtChild child)
      (i ::ᵥ evaluate (scratchTable annotationBase (measureStage F)) (i ::ᵥ ps) ::ᵥ ps) =
        Encodable.encode (bounds q).2 := by
  rw [listAtChild,unaryValue,priorRawValue (measureStage F) child annotationBase i q ps read before,earlier]
  exact readMeasureTail q

private theorem termAtRank (F : Program 1) (fit : TermMeasureCalibrated F)
    (i : Nat) (ps : List.Vector Nat 2)
    (earlier : ∀ q ≤ i, evaluate (scratchRow annotationBase (measureStage F))
      (q ::ᵥ ps) = measureCode q) :
    let old := evaluate (scratchTable annotationBase (measureStage F)) (i ::ᵥ ps)
    evaluate (measureTermStage F) (i ::ᵥ old ::ᵥ ps) = Encodable.encode (bounds (i+1)).1 := by
  intro old
  classical
  let xs := i ::ᵥ old ::ᵥ ps
  have readField (j tag : Nat) (fs : List Nat) (seen : unpackNode (i+1) = some (tag,fs)) :
      evaluate (measureField j) xs = fs.getD j 0 :=
    fieldValue i old j tag ps fs seen
  have term (j tag : Nat) (fs : List Nat) (seen : unpackNode (i+1) = some (tag,fs))
      (located : j < fs.length) :
      evaluate (typeAtChild (measureField j)) xs = Encodable.encode (bounds (fs.getD j 0)).1 :=
    let small := Nat.lt_succ_iff.mp (storedFieldBelow seen j located)
    termColumn F (measureField j) i (fs.getD j 0) ps (readField j tag fs seen) small (earlier _ small)
  have args (j tag : Nat) (fs : List Nat) (seen : unpackNode (i+1) = some (tag,fs))
      (located : j < fs.length) :
      evaluate (listAtChild (measureField j)) xs = Encodable.encode (bounds (fs.getD j 0)).2 :=
    let small := Nat.lt_succ_iff.mp (storedFieldBelow seen j located)
    argsColumn F (measureField j) i (fs.getD j 0) ps (readField j tag fs seen) small (earlier _ small)
  have isName (tag : Nat) (fs : List Nat) (seen : unpackNode (i+1) = some (tag,fs))
      (kind : tag = 0 ∨ tag = 1) :
      evaluate namedMeasureRow xs = Encodable.encode (bounds (i+1)).1 := by
    rw [namedMeasureRow,binaryValue,literalEvaluation,readField 1 tag fs seen,exactPairingEvaluation,
      termBounds seen]
    rcases kind with rfl | rfl <;>
      simp only [termMeasure,Encodable.encode_prod_val,Encodable.encode_nat]
  simp only [measureTermStage,rawConstructorRows,xs,measuredHeaderBranch]
  by_cases h0 : MeasuredHeaderHit 0 2 (i+1)
  · rw [if_pos h0]
    obtain ⟨fs,seen,_⟩ := h0
    exact isName 0 fs seen (Or.inl rfl)
  rw [if_neg h0]
  by_cases h1 : MeasuredHeaderHit 1 2 (i+1)
  · rw [if_pos h1]
    obtain ⟨fs,seen,_⟩ := h1
    exact isName 1 fs seen (Or.inr rfl)
  rw [if_neg h1]
  by_cases h2 : MeasuredHeaderHit 2 2 (i+1)
  · rw [if_pos h2]
    obtain ⟨fs,seen,len⟩ := h2
    have pos : 1 < fs.length := by omega
    change evaluate (unaryAfter lambdaBump (typeAtChild (measureField 1))) xs = _
    rw [unaryValue,term 1 2 fs seen pos,termBounds seen]
    simp only [termMeasure,previous (storedFieldBelow seen 1 pos)]
    obtain ⟨d,w⟩ := (bounds (fs.getD 1 0)).1
    exact exact_CoverLambdaBumpCalibration d w
  rw [if_neg h2]
  by_cases h3 : MeasuredHeaderHit 3 1 (i+1)
  · rw [if_pos h3]
    obtain ⟨fs,seen,_⟩ := h3
    change evaluate (literal 4 (Encodable.encode ((1,0) : Nat × Nat))) xs = _
    rw [literalEvaluation,termBounds seen]
    rfl
  rw [if_neg h3]
  by_cases h4 : MeasuredHeaderHit 4 2 (i+1)
  · rw [if_pos h4]
    obtain ⟨fs,seen,len⟩ := h4
    have pos : 1 < fs.length := by omega
    change evaluate (unaryAfter lambdaBump (listAtChild (measureField 1))) xs = _
    rw [unaryValue,args 1 4 fs seen pos,termBounds seen]
    simp only [termMeasure,previous (storedFieldBelow seen 1 pos)]
    obtain ⟨d,w⟩ := (bounds (fs.getD 1 0)).2
    exact exact_CoverLambdaBumpCalibration d w
  rw [if_neg h4]
  by_cases h5 : MeasuredHeaderHit 5 5 (i+1)
  · rw [if_pos h5]
    obtain ⟨fs,seen,len⟩ := h5
    have posL : 3 < fs.length := by omega
    have posR : 4 < fs.length := by omega
    let reads : Fin 3 → Program 4 :=
      ![measureField 2,listAtChild (measureField 3),listAtChild (measureField 4)]
    change evaluate numberedJoin (List.Vector.ofFn (fun j => evaluate (reads j) xs)) = _
    rw [vectorThree]
    change evaluate numberedJoin (evaluate (measureField 2) xs ::ᵥ
      evaluate (listAtChild (measureField 3)) xs ::ᵥ
      evaluate (listAtChild (measureField 4)) xs ::ᵥ nil) = _
    rw [readField 2 5 fs seen,args 3 5 fs seen posL,args 4 5 fs seen posR,termBounds seen]
    simp only [termMeasure,previous (storedFieldBelow seen 3 posL),previous (storedFieldBelow seen 4 posR)]
    obtain ⟨dl,wl⟩ := (bounds (fs.getD 3 0)).2
    obtain ⟨dr,wr⟩ := (bounds (fs.getD 4 0)).2
    exact exact_CoverNumberedJoin (fs.getD 2 0) dl dr wl wr
  rw [if_neg h5]
  by_cases h6 : MeasuredHeaderHit 6 4 (i+1)
  · rw [if_pos h6]
    obtain ⟨fs,seen,len⟩ := h6
    have posL : 2 < fs.length := by omega
    have posR : 3 < fs.length := by omega
    change evaluate (binaryAfter chosenCombine (typeAtChild (measureField 2))
      (typeAtChild (measureField 3))) xs = _
    rw [binaryValue,term 2 6 fs seen posL,term 3 6 fs seen posR,
      exact_ChosenAuxMeasureCombine,termBounds seen]
    simp only [termMeasure,previous (storedFieldBelow seen 2 posL),previous (storedFieldBelow seen 3 posR),
      combine,readMeasure,Encodable.encodek,Option.getD_some,auxiliaryMeasure]
  rw [if_neg h6,unaryValue,keyValue]
  exact fit (i+1)

private theorem cellIsBit (q : Nat) : run cellGood q = 0 ∨ run cellGood q = 1 := by
  unfold run cellGood
  rw [evalBranch]
  split
  · left
    rfl
  · unfold NumberedWindowInternalSparseFieldCell.atPredecessor
    rw [evaluate,vectorOne]
    unfold good
    rw [evalBranch]
    split
    · right
      rfl
    · left
      rfl

private theorem argsAtRank (F : Program 1) (i : Nat) (ps : List.Vector Nat 2)
    (earlier : ∀ q ≤ i, evaluate (scratchRow annotationBase (measureStage F))
      (q ::ᵥ ps) = measureCode q) :
    let old := evaluate (scratchTable annotationBase (measureStage F)) (i ::ᵥ ps)
    evaluate measureArgsStage (i ::ᵥ old ::ᵥ ps) = Encodable.encode (bounds (i+1)).2 := by
  intro old
  let xs := i ::ᵥ old ::ᵥ ps
  rw [measureArgsStage,evalBranch,unaryValue,keyValue]
  cases cell : chosenCell (i+1) with
  | none =>
    have zero := (cellIsBit (i+1)).resolve_right (noFlagOfNone cell)
    have missing := (allInput.2 i).symm.trans cell
    rw [if_pos zero]
    simp only [bounds,argsNext,missing,Option.map_none,Option.getD_none]
    rfl
  | some ht =>
    obtain ⟨h,t⟩ := ht
    have ok := (allInput.2 i).symm.trans cell
    have ⟨_,hb,tb⟩ := decoded ok
    have reading := headTailOfCell cell
    let pc := unaryAfter cellHead currentKey
    let pt := unaryAfter cellTail currentKey
    have hRead : evaluate pc xs = h := by simp only [pc,xs,unaryValue,keyValue,reading.1]
    have tRead : evaluate pt xs = t := by simp only [pt,xs,unaryValue,keyValue,reading.2]
    have hOld := termColumn F pc i h ps hRead hb (earlier h hb)
    have tOld := argsColumn F pt i t ps tRead tb (earlier t tb)
    rw [flagOfCell cell,if_neg (by decide : (1 : Nat) ≠ 0),binaryValue,hOld,tOld,
      exact_ChosenAuxMeasureCombine]
    simp only [NumberedWindowCoverBoundsAlgorithm.bounds,argsNext,ok,Option.map_some,Option.getD_some,
      previous (Nat.lt_succ_of_le hb),previous (Nat.lt_succ_of_le tb)]
    simp only [combine,readMeasure,Encodable.encodek,Option.getD_some,auxiliaryMeasure]
    congr 2
    omega

private theorem rowFit (F : Program 1) (fit : TermMeasureCalibrated F)
    (ps : List.Vector Nat 2) (q : Nat) :
    evaluate (scratchRow annotationBase (measureStage F)) (q ::ᵥ ps) = measureCode q := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    cases q with
    | zero =>
      rw [rowZero]
      change evaluate fieldCons (List.Vector.ofFn (fun _ : Fin 2 => (0 : Nat))) = pair 0 0 + 1
      rw [vectorTwo,consValue]
    | succ i =>
      rw [rowSucc]
      change evaluate (binaryAfter fieldCons (measureTermStage F) measureArgsStage)
        (i ::ᵥ evaluate (scratchTable annotationBase (measureStage F)) (i ::ᵥ ps) ::ᵥ ps) = _
      rw [binaryValue,consValue,termAtRank F fit i ps (fun n hn => ih n (Nat.lt_succ_of_le hn)),
          argsAtRank F i ps (fun n hn => ih n (Nat.lt_succ_of_le hn))]
      rfl

set_option maxHeartbeats 1200000 in
theorem exact_ConstructorMeasureColumns : ConstructorMeasureColumns := by
  intro F fit
  have measured (q : Nat) : run (measureRow F) q = measureCode q := by
    unfold run measureRow
    rw [evaluate,vectorThree]
    exact rowFit F fit (0 ::ᵥ 0 ::ᵥ nil) q
  constructor
  · intro q
    change run (actualTermMeasure F) q = _
    rw [actualTermMeasure,applyValue,measured]
    exact readMeasureHead q
  · intro q
    change run (actualArgsMeasure F) q = _
    rw [actualArgsMeasure,applyValue,measured]
    exact readMeasureTail q

#print axioms exact_ConstructorMeasureColumns

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasureNumericProofV1
