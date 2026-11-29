module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesPackedProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserTableEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeArityEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeCellEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldCellEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchProgramControlProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseDecode
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAuxGuardNumericProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationStepPeelEvaluationSupportProof
import LogicLineages.PersistentMarking.NumberedWindowAtomicRawStepFieldProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceCalibrationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestEvaluationProof

/-! Calibrate both row columns on every original input, including malformed codes.
Frozen target SHA-256 `9abab2b6ddb05a264504ec839ea31d39fcdaa45a46d56599b024add3c8625b71`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAnnotationNumericProofV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion
open InternalAcceptance (constantZero)
open InternalAcceptanceCalibrationProof (evalBranch)
open InternalApplicationStepPeelEvaluationSupportProof (conjunctionEvaluation)
open InternalEqualityTestEvaluationProof (vectorOne vectorTwo exactSubtractionEvaluation)
open NumberedWindowAnnotationAlgorithm (annotations termNext termParts argsNext table arrow declaration)
open NumberedWindowAtomicRawStepFieldProof (codeOfNode)
open NumberedWindowInternalLiteralAuxGuardNumericProof (fieldBelow previous)
open NumberedWindowFieldAlgorithm (pack packNode unpackNode)
open NumberedWindowInternalAuxExchangeMemoStepTargets (unaryAfter binaryAfter currentKey)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeDispatchProgramControlProof (literalEvaluation)
open NumberedWindowInternalSparseFieldCell (cellGood cellHead cellTail chosenCell)
open NumberedWindowInternalSparseFieldCellEvaluationProof (allInput)
open NumberedWindowInternalSparseFieldParser (scratchTable scratchRow)
open NumberedWindowInternalSparseFieldParserTableEvaluationProof (rowZero rowSucc lookupAt)
open NumberedWindowInternalSparsePair (fieldCons)
open NumberedWindowInternalSparsePairEvaluationProof (consValue)
open NumberedWindowInternalSparsePathEnvelope (run applyUnary nodeGood field)
open NumberedWindowInternalSparsePathEnvelopeArityEvaluationProof (nodeArity)
open NumberedWindowInternalSparsePathEnvelopeCellEvaluationProof
  (cellAt codeOfCell flagOfCell noFlagOfNone headTailOfCell)
open NumberedWindowPairAlgorithm (pair)
open Paper16AccessibilityMilestoneConstructorCoordinatesPackedProofV1 (fieldPacked)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1

theorem unaryValue (f : Program 1) (p : Program 4) (xs : List.Vector Nat 4) :
    evaluate (unaryAfter f p) xs = run f (evaluate p xs) := by
  unfold unaryAfter run
  rw [evaluate,vectorOne]

theorem binaryValue (f : Program 2) (p q : Program 4) (xs : List.Vector Nat 4) :
    evaluate (binaryAfter f p q) xs = evaluate f (evaluate p xs ::ᵥ evaluate q xs ::ᵥ nil) := by
  unfold binaryAfter
  rw [evaluate,vectorTwo]
  rfl

theorem keyValue (i old : Nat) (ps : List.Vector Nat 2) :
    evaluate currentKey (i ::ᵥ old ::ᵥ ps) = i+1 := by
  rw [currentKey,unaryValue]
  rfl

theorem applyValue (f g : Program 1) (x : Nat) : run (applyUnary f g) x = run f (run g x) := by
  unfold applyUnary run
  rw [evaluate,vectorOne]

def HeaderHit (tag arity raw : Nat) : Prop :=
  ∃ fs, unpackNode raw = some (tag,fs) ∧ fs.length = arity

theorem headerTests (tag arity raw : Nat) : run (header tag arity) raw ≠ 0 ↔ HeaderHit tag arity raw := by
  have one : run (header tag arity) raw = 1 ↔ HeaderHit tag arity raw :=
    nodeArity (literal 1 tag) arity raw tag (literalEvaluation 1 tag (raw ::ᵥ nil))
  have bit : run (header tag arity) raw = 0 ∨ run (header tag arity) raw = 1 := by
    unfold run header nodeGood
    rw [conjunctionEvaluation]
    split <;> simp
  rcases bit with zero | yes
  · rw [zero] at one ⊢
    exact ⟨fun h => (h rfl).elim, fun h _ => (by decide : (0 : Nat) ≠ 1) (one.mpr h)⟩
  · rw [yes]
    exact ⟨fun _ => one.mp yes,fun _ => by decide⟩

theorem branchAtHeader (tag arity i old : Nat) (ps : List.Vector Nat 2) (x y : Program 4) :
    let xs := i ::ᵥ old ::ᵥ ps
    letI := Classical.propDecidable
    evaluate (InternalAcceptance.branch (unaryAfter (header tag arity) currentKey) x y) xs =
      if HeaderHit tag arity (i+1) then evaluate y xs else evaluate x xs := by
  intro xs
  classical
  rw [evalBranch,unaryValue,keyValue]
  by_cases hit : HeaderHit tag arity (i+1)
  · simp only [if_pos hit,if_neg ((headerTests tag arity (i+1)).mpr hit)]
  · have zero : run (header tag arity) (i+1) = 0 := by
      by_contra bad
      exact hit ((headerTests tag arity (i+1)).mp bad)
    simp only [if_neg hit,if_pos zero]

theorem fieldValue (i old j tag : Nat) (ps : List.Vector Nat 2) (fs : List Nat)
    (seen : unpackNode (i+1) = some (tag,fs)) :
    evaluate (unaryAfter (field j) currentKey) (i ::ᵥ old ::ᵥ ps) = fs.getD j 0 := by
  rw [unaryValue,keyValue,codeOfNode seen,fieldPacked]
  clear seen
  induction j generalizing fs with
  | zero => cases fs <;> rfl
  | succ n ih => cases fs with
    | nil => rfl
    | cons x fs => exact ih fs

theorem priorRawValue (R child : Program 4) (Base : Program 2) (i q : Nat)
    (ps : List.Vector Nat 2)
    (read : evaluate child (i ::ᵥ evaluate (scratchTable Base R) (i ::ᵥ ps) ::ᵥ ps) = q)
    (earlier : q ≤ i) :
    evaluate (priorRawRow child) (i ::ᵥ evaluate (scratchTable Base R) (i ::ᵥ ps) ::ᵥ ps) =
      evaluate (scratchRow Base R) (q ::ᵥ ps) := by
  unfold priorRawRow
  rw [evaluate,vectorTwo]
  change evaluate InternalRawListRecursion.lookup
    (evaluate (binaryAfter InternalEqualityTest.subtract child (.projection 0))
      (i ::ᵥ evaluate (scratchTable Base R) (i ::ᵥ ps) ::ᵥ ps) ::ᵥ
      evaluate (scratchTable Base R) (i ::ᵥ ps) ::ᵥ nil) = _
  rw [binaryValue,read,exactSubtractionEvaluation]
  exact lookupAt Base R ps i q earlier

private theorem annotationEarlier {n q : Nat} (earlier : q < n) :
    (table n)[q]? = some (annotations q) :=
  previous table annotations rfl (fun _ => rfl) earlier

private theorem nodeChild (raw tag : Nat) (fs : List Nat) (q : Nat)
    (seen : unpackNode raw = some (tag,fs)) (member : q ∈ fs) : q < raw :=
  fieldBelow seen member

private theorem rawPairBounds (a b : Nat) : a ≤ pair a b ∧ b ≤ pair a b := by
  let s := a+b
  have hs : s ≤ s*s := by
    by_cases z : s = 0
    · rw [z] <;> exact Nat.zero_le _
    · have one : 1 ≤ s := Nat.pos_of_ne_zero z
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left s one
  have h := Nat.le_trans hs (Nat.le_add_right (s*s) a)
  exact ⟨Nat.le_trans (Nat.le_add_right a b) h,Nat.le_trans (Nat.le_add_left b a) h⟩

private theorem readType (F D : Program 1) (q : Nat) (ps : List.Vector Nat 2)
    (reported : evaluate (scratchRow annotationBase (annotationStage F D)) (q ::ᵥ ps) =
      pair (annotations q).1 (pack (annotations q).2) + 1) :
    run cellHead (evaluate (scratchRow annotationBase (annotationStage F D)) (q ::ᵥ ps)) =
      (annotations q).1 := by
  rw [reported]
  exact (headTailOfCell (cellAt (annotations q).1 (pack (annotations q).2))).1

private theorem readArgs (F D : Program 1) (q : Nat) (ps : List.Vector Nat 2)
    (reported : evaluate (scratchRow annotationBase (annotationStage F D)) (q ::ᵥ ps) =
      pair (annotations q).1 (pack (annotations q).2) + 1) :
    run cellTail (evaluate (scratchRow annotationBase (annotationStage F D)) (q ::ᵥ ps)) =
      pack (annotations q).2 := by
  rw [reported]
  exact (headTailOfCell (cellAt (annotations q).1 (pack (annotations q).2))).2

private theorem termAtRank (F D : Program 1) (fitF : AnnotationTypeFit F) (fitD : DeclarationTypeFit D)
    (i : Nat) (ps : List.Vector Nat 2)
    (earlier : ∀ q ≤ i, evaluate (scratchRow annotationBase (annotationStage F D)) (q ::ᵥ ps) =
      pair (annotations q).1 (pack (annotations q).2) + 1) :
    let old := evaluate (scratchTable annotationBase (annotationStage F D)) (i ::ᵥ ps)
    evaluate (annotationStageType F D) (i ::ᵥ old ::ᵥ ps) = (annotations (i+1)).1 := by
  intro old
  classical
  let xs := i ::ᵥ old ::ᵥ ps
  let fa := unaryAfter (field 0) currentKey
  let fb := unaryAfter (field 1) currentKey
  have rf (slot tag : Nat) (fs : List Nat) (seen : unpackNode (i+1) = some (tag,fs)) :
      evaluate (unaryAfter (field slot) currentKey) xs = fs.getD slot 0 :=
    fieldValue i old slot tag ps fs seen
  have result (tag : Nat) (fs : List Nat) (seen : unpackNode (i+1) = some (tag,fs)) :
      (annotations (i+1)).1 = termParts (table (i+1)) tag fs := by
    simp only [annotations,termNext,seen,Option.map_some,Option.getD_some]
  change evaluate (rawConstructorRows (unaryAfter F currentKey)
    ![fa,fa,binaryAfter fieldCons fa (typeAtChild fb),fa,unaryAfter D fa,fb,fb]) xs = _
  simp only [rawConstructorRows, xs, branchAtHeader]
  by_cases h0 : HeaderHit 0 2 (i+1)
  · rw [if_pos h0]
    obtain ⟨fs,seen,len⟩ := h0
    change evaluate fa xs = _
    rw [rf 0 0 fs seen,result 0 fs seen]
    rfl
  rw [if_neg h0]
  by_cases h1 : HeaderHit 1 2 (i+1)
  · rw [if_pos h1]
    obtain ⟨fs,seen,len⟩ := h1
    change evaluate fa xs = _
    rw [rf 0 1 fs seen,result 1 fs seen]
    rfl
  rw [if_neg h1]
  by_cases h2 : HeaderHit 2 2 (i+1)
  · rw [if_pos h2]
    obtain ⟨fs,seen,len⟩ := h2
    change evaluate (binaryAfter fieldCons fa (typeAtChild fb)) xs = _
    let child := fs.getD 1 0
    have inList : child ∈ fs := by
      rcases fs with _ | ⟨dom,_ | ⟨body,more⟩⟩
      · simp at len
      · simp at len
      · simp [child]
    have hlt : child < i+1 := nodeChild (i+1) 2 fs child seen inList
    have readBody := priorRawValue (annotationStage F D) fb annotationBase i child ps
      (rf 1 2 fs seen) (Nat.lt_succ_iff.mp hlt)
    have bodyTy : evaluate (typeAtChild fb) xs = (annotations child).1 := by
      rw [typeAtChild,unaryValue,readBody]
      exact readType F D child ps (earlier child (Nat.lt_succ_iff.mp hlt))
    rw [binaryValue,rf 0 2 fs seen,bodyTy,consValue,result 2 fs seen]
    have atChild := annotationEarlier hlt
    simp only [child,List.getD_eq_getElem?_getD] at atChild
    simp only [termParts,arrow,child,List.getD_eq_getElem?_getD,atChild,Option.getD_some]
  rw [if_neg h2]
  by_cases h3 : HeaderHit 3 1 (i+1)
  · rw [if_pos h3]
    obtain ⟨fs,seen,len⟩ := h3
    change evaluate fa xs = _
    rw [rf 0 3 fs seen,result 3 fs seen]
    rfl
  rw [if_neg h3]
  by_cases h4 : HeaderHit 4 2 (i+1)
  · rw [if_pos h4]
    obtain ⟨fs,seen,len⟩ := h4
    change evaluate (unaryAfter D fa) xs = _
    rw [unaryValue,rf 0 4 fs seen,result 4 fs seen]
    exact fitD (fs.getD 0 0)
  rw [if_neg h4]
  by_cases h5 : HeaderHit 5 5 (i+1)
  · rw [if_pos h5]
    obtain ⟨fs,seen,len⟩ := h5
    change evaluate fb xs = _
    rw [rf 1 5 fs seen,result 5 fs seen]
    rfl
  rw [if_neg h5]
  by_cases h6 : HeaderHit 6 4 (i+1)
  · rw [if_pos h6]
    obtain ⟨fs,seen,len⟩ := h6
    change evaluate fb xs = _
    rw [rf 1 6 fs seen,result 6 fs seen]
    rfl
  rw [if_neg h6,unaryValue,keyValue]
  exact fitF (i+1)

private theorem cellIsBit (q : Nat) : run cellGood q = 0 ∨ run cellGood q = 1 := by
  unfold run cellGood
  rw [evalBranch]
  split
  · left
    rfl
  · unfold NumberedWindowInternalSparseFieldCell.atPredecessor
    rw [evaluate,vectorOne]
    unfold NumberedWindowInternalSparseDecode.good
    rw [evalBranch]
    split
    · right
      rfl
    · left
      rfl

private theorem argsAtRank (F D : Program 1) (i : Nat) (ps : List.Vector Nat 2)
    (earlier : ∀ q ≤ i, evaluate (scratchRow annotationBase (annotationStage F D)) (q ::ᵥ ps) =
      pair (annotations q).1 (pack (annotations q).2) + 1) :
    let old := evaluate (scratchTable annotationBase (annotationStage F D)) (i ::ᵥ ps)
    evaluate annotationStageArgs (i ::ᵥ old ::ᵥ ps) = pack (annotations (i+1)).2 := by
  intro old
  let xs := i ::ᵥ old ::ᵥ ps
  rw [annotationStageArgs,evalBranch,unaryValue,keyValue]
  cases cell : chosenCell (i+1) with
  | none =>
    have z := (cellIsBit (i+1)).resolve_right (noFlagOfNone cell)
    have none := (allInput.2 i).symm.trans cell
    rw [if_pos z]
    simp only [annotations,argsNext,none,Option.map_none,Option.getD_none,pack]
    rfl
  | some ht =>
    obtain ⟨h,t⟩ := ht
    have flag := flagOfCell cell
    have ok := (allInput.2 i).symm.trans cell
    have code := codeOfCell cell
    have hb := Nat.lt_succ_iff.mp (show h < i+1 from code ▸ Nat.lt_succ_of_le (rawPairBounds h t).1)
    have tb := Nat.lt_succ_iff.mp (show t < i+1 from code ▸ Nat.lt_succ_of_le (rawPairBounds h t).2)
    have reading := headTailOfCell cell
    let pa := unaryAfter cellHead currentKey
    let pb := unaryAfter cellTail currentKey
    have hRead : evaluate pa xs = h := by simp only [pa,xs,unaryValue,keyValue,reading.1]
    have tRead : evaluate pb xs = t := by simp only [pb,xs,unaryValue,keyValue,reading.2]
    have hType : evaluate (typeAtChild pa) xs = (annotations h).1 := by
      rw [typeAtChild,unaryValue,priorRawValue (annotationStage F D) pa annotationBase i h ps hRead hb]
      exact readType F D h ps (earlier h hb)
    have tList : evaluate (listAtChild pb) xs = pack (annotations t).2 := by
      rw [listAtChild,unaryValue,priorRawValue (annotationStage F D) pb annotationBase i t ps tRead tb]
      exact readArgs F D t ps (earlier t tb)
    rw [flag,if_neg (by decide : (1 : Nat) ≠ 0),binaryValue,hType,tList,consValue]
    simp only [annotations,argsNext,ok,Option.map_some,Option.getD_some,List.getD_eq_getElem?_getD,
      annotationEarlier (Nat.lt_succ_of_le hb),annotationEarlier (Nat.lt_succ_of_le tb),pack]

private theorem rowFit (F D : Program 1) (fitF : AnnotationTypeFit F) (fitD : DeclarationTypeFit D)
    (ps : List.Vector Nat 2) (q : Nat) :
    evaluate (scratchRow annotationBase (annotationStage F D)) (q ::ᵥ ps) =
      pair (annotations q).1 (pack (annotations q).2) + 1 := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    cases q with
    | zero =>
      rw [rowZero]
      change evaluate fieldCons (List.Vector.ofFn (fun _ : Fin 2 => (0 : Nat))) = pair 0 0 + 1
      rw [vectorTwo,consValue]
    | succ i =>
      rw [rowSucc]
      change evaluate (binaryAfter fieldCons (annotationStageType F D) annotationStageArgs)
        (i ::ᵥ evaluate (scratchTable annotationBase (annotationStage F D)) (i ::ᵥ ps) ::ᵥ ps) = _
      rw [binaryValue,consValue,
        termAtRank F D fitF fitD i ps (fun n hn => ih n (Nat.lt_succ_of_le hn)),
        argsAtRank F D i ps (fun n hn => ih n (Nat.lt_succ_of_le hn))]

theorem exact_OriginalAnnotationMemo : OriginalAnnotationMemo := by
  intro F D fitF fitD
  have read (q : Nat) :
      run (annotationRow F D) q =
        evaluate (scratchRow annotationBase (annotationStage F D)) (q ::ᵥ 0 ::ᵥ 0 ::ᵥ nil) := by
    unfold run annotationRow
    have tape : (List.Vector.ofFn fun j : Fin 3 =>
      evaluate ((![.projection 0,constantZero 1,constantZero 1] : Fin 3 → Program 1) j) (q ::ᵥ nil)) =
      q ::ᵥ 0 ::ᵥ 0 ::ᵥ nil := by
      apply List.Vector.ext
      intro j
      rw [List.Vector.get_ofFn]
      exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun k => Fin.elim0 k))) j
    rw [evaluate,tape]
  constructor
  · intro q
    change run (annType F D) q = _
    rw [annType,applyValue,read]
    exact readType F D q _ (rowFit F D fitF fitD _ q)
  · intro q
    change run (annArgs F D) q = _
    rw [annArgs,applyValue,read]
    exact readArgs F D q _ (rowFit F D fitF fitD _ q)

#print axioms exact_OriginalAnnotationMemo

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAnnotationNumericProofV1
