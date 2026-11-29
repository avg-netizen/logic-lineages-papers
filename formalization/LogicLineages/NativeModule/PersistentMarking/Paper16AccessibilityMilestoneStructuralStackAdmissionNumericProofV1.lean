module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmissionSourceProofV3
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAnnotationNumericProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserTableEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldCellEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseDecode
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeCellEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeArityEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserRawPairProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAuxGuardNumericProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipNumericChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchProgramControlProof
import LogicLineages.OrdinalComparison.TerminationOrdering.NumberedMultisetNumericSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceCalibrationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationStepPeelEvaluationSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestEvaluationProof

/-! Select the original syntax and finite admission on the same raw table.
Frozen target SHA-256 `5bb09e4725e058ec120fecbed95f6328bb2b84fdccb76867a4add90b0359a51a`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmissionNumericProofV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering ID1Completion
open InternalAcceptance (conjunction constantZero)
open InternalLessThan (constantOne)
open InternalAcceptanceCalibrationProof (evalBranch)
open InternalApplicationStepPeelEvaluationSupportProof (conjunctionEvaluation)
open InternalEqualityTestEvaluationProof (vectorOne vectorTwo)
open NumberedWindowAdmissionAlgorithm (Window)
open NumberedWindowAnnotationAlgorithm (annotations arrow)
open NumberedWindowFieldAlgorithm (unpackNode)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalAuxExchangeMemoStepTargets (currentKey unaryAfter binaryAfter)
open NumberedWindowInternalSparseFieldCell (cellGood cellHead cellTail chosenCell)
open NumberedWindowInternalSparseFieldCellEvaluationProof (allInput)
open NumberedWindowInternalSparseFieldParser (scratchRow scratchTable)
open NumberedWindowInternalSparseFieldParserTableEvaluationProof (rowZero rowSucc)
open NumberedWindowInternalSparseFieldParserRawPairProof (tailBound)
open NumberedWindowInternalSparsePair (fieldCons)
open NumberedWindowInternalSparsePairEvaluationProof (consValue)
open NumberedWindowInternalSparsePathEnvelope (run field nodeGood)
open NumberedWindowInternalSparsePathEnvelopeArityEvaluationProof (nodeArity)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalSparsePathEnvelopeCellEvaluationProof
  (cellAt codeOfCell flagOfCell noFlagOfNone headTailOfCell)
open NumberedWindowInternalSparseScratchMembership (scratchMember)
open NumberedWindowInternalSparseScratchMembershipNumericChecks (exact_AllInputScratchMembership)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeDispatchProgramControlProof (literalEvaluation)
open NumberedWindowInternalLiteralAuxGuardNumericProof (fieldBelow)
open NumberedWindowPairAlgorithm (pair)
open NumberedMultisetNumeric (numbersNumber)
open NumberedMultisetNumericSupportProof (numbersRoundTrip)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1
open Paper16AccessibilityMilestoneStructuralStackAnnotationNumericProofV1
  (unaryValue binaryValue keyValue applyValue fieldValue priorRawValue)
open Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3
open Paper16AccessibilityMilestoneStructuralStackAdmissionSourceTargetsV3
open Paper16AccessibilityMilestoneStructuralStackAdmissionSourceProofV3 (exact_GuardSourceRecurrence)

private theorem andValue {n : Nat} (p q : Program n) (v : List.Vector Nat n) (a b : Bool)
    (left : evaluate p v = a.toNat) (right : evaluate q v = b.toNat) :
    evaluate (conjunction p q) v = (a && b).toNat := by
  rw [conjunctionEvaluation,left,right]
  cases a <;> cases b <;> rfl

private theorem memValue (codes : List Nat) (k : Nat) :
    run (literalMember codes) k = (codes.contains k).toNat := by
  have code (xs : List Nat) : Encodable.encode xs = numbersNumber xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [Encodable.encode_list_cons,Encodable.encode_nat,ih,numbersNumber,Nat.add_comm 1] <;> rfl
  unfold run literalMember
  rw [evaluate,vectorTwo]
  change evaluate scratchMember
    (evaluate (literal 1 (Encodable.encode codes)) (k ::ᵥ nil) ::ᵥ k ::ᵥ nil) = _
  rw [literalEvaluation,exact_AllInputScratchMembership,code,numbersRoundTrip]
  change (codes.any (fun x => x == k)).toNat = _
  congr 1
  induction codes with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.any_cons,List.contains_cons,ih]
    have sym : (a == k) = (k == a) := by
      by_cases same : a = k
      · subst a
        rfl
      · simp [beq_iff_eq,same,Ne.symm same]
    rw [sym]

private abbrev codeAt (w : Option Window) (q : Nat) :=
  pair (guardColumns w q).1.toNat (guardColumns w q).2.toNat + 1

private theorem typeEarlier (w : Option Window) (R child : Program 4) (i q : Nat)
    (ps : List.Vector Nat 2)
    (read : evaluate child (i ::ᵥ evaluate (scratchTable guardBase R) (i ::ᵥ ps) ::ᵥ ps) = q)
    (small : q ≤ i)
    (held : evaluate (scratchRow guardBase R) (q ::ᵥ ps) = codeAt w q) :
    evaluate (typeAtChild child) (i ::ᵥ evaluate (scratchTable guardBase R) (i ::ᵥ ps) ::ᵥ ps) =
      (guardColumns w q).1.toNat := by
  rw [typeAtChild,unaryValue,priorRawValue R child guardBase i q ps read small,held]
  exact (headTailOfCell (cellAt (guardColumns w q).1.toNat (guardColumns w q).2.toNat)).1

private theorem listEarlier (w : Option Window) (R child : Program 4) (i q : Nat)
    (ps : List.Vector Nat 2)
    (read : evaluate child (i ::ᵥ evaluate (scratchTable guardBase R) (i ::ᵥ ps) ::ᵥ ps) = q)
    (small : q ≤ i)
    (held : evaluate (scratchRow guardBase R) (q ::ᵥ ps) = codeAt w q) :
    evaluate (listAtChild child) (i ::ᵥ evaluate (scratchTable guardBase R) (i ::ᵥ ps) ::ᵥ ps) =
      (guardColumns w q).2.toNat := by
  rw [listAtChild,unaryValue,priorRawValue R child guardBase i q ps read small,held]
  exact (headTailOfCell (cellAt (guardColumns w q).1.toNat (guardColumns w q).2.toNat)).2

private def HeaderWitness (tag arity raw : Nat) : Prop :=
  ∃ fs, unpackNode raw = some (tag,fs) ∧ fs.length = arity

private theorem headerTests (tag arity raw : Nat) : run (header tag arity) raw ≠ 0 ↔ HeaderWitness tag arity raw := by
  have one : run (header tag arity) raw = 1 ↔ HeaderWitness tag arity raw :=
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

private theorem branchAtHeader (tag arity i old : Nat) (ps : List.Vector Nat 2) (x y : Program 4) :
    let xs := i ::ᵥ old ::ᵥ ps
    letI := Classical.propDecidable
    evaluate (InternalAcceptance.branch (unaryAfter (header tag arity) currentKey) x y) xs =
      if HeaderWitness tag arity (i+1) then evaluate y xs else evaluate x xs := by
  intro xs
  classical
  rw [evalBranch,unaryValue,keyValue]
  by_cases hit : HeaderWitness tag arity (i+1)
  · simp only [if_pos hit,if_neg ((headerTests tag arity (i+1)).mpr hit)]
  · have zero : run (header tag arity) (i+1) = 0 := by
      by_contra bad
      exact hit ((headerTests tag arity (i+1)).mp bad)
    simp only [if_neg hit,if_pos zero]

private theorem rejectHeaders (w : Option Window) (q : Nat)
    (n0 : ¬ HeaderWitness 0 2 q) (n1 : ¬ HeaderWitness 1 2 q)
    (n2 : ¬ HeaderWitness 2 2 q) (n3 : ¬ HeaderWitness 3 1 q)
    (n4 : ¬ HeaderWitness 4 2 q) (n5 : ¬ HeaderWitness 5 5 q)
    (n6 : ¬ HeaderWitness 6 4 q) : (expectedGuardTerm w q).toNat = 0 := by
  cases seen : unpackNode q with
  | none => simp only [expectedGuardTerm,seen]; rfl
  | some x =>
    obtain ⟨tag,fs⟩ := x
    rcases tag with _ | _ | _ | _ | _ | _ | _ | tag
    all_goals rcases fs with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,_ | ⟨e,_ | ⟨f,rest⟩⟩⟩⟩⟩⟩
    all_goals simp only [expectedGuardTerm,seen]
    all_goals first
      | rfl
      | exact (n0 ⟨_,seen,rfl⟩).elim
      | exact (n1 ⟨_,seen,rfl⟩).elim
      | exact (n2 ⟨_,seen,rfl⟩).elim
      | exact (n3 ⟨_,seen,rfl⟩).elim
      | exact (n4 ⟨_,seen,rfl⟩).elim
      | exact (n5 ⟨_,seen,rfl⟩).elim
      | exact (n6 ⟨_,seen,rfl⟩).elim

private theorem termAtStage (w : Option Window) (Ann Ty Head Arrow : Program 1)
    (ann : AnnotationTypeFit Ann)
    (typeFit : ∀ q, run Ty q = (guardStoredType w q).toNat)
    (headFit : ∀ q, run Head q = (guardStoredHead w q).toNat)
    (arrowFit : ∀ q, run Arrow q = (guardArrow w q).toNat)
    (i : Nat) (ps : List.Vector Nat 2)
    (earlier : ∀ q ≤ i, evaluate (scratchRow guardBase (guardStage Ann Ty Head Arrow))
      (q ::ᵥ ps) = codeAt w q) :
    let R := guardStage Ann Ty Head Arrow
    let old := evaluate (scratchTable guardBase R) (i ::ᵥ ps)
    evaluate (termGuardStage Ann Ty Head Arrow) (i ::ᵥ old ::ᵥ ps) = (expectedGuardTerm w (i+1)).toNat := by
  intro R old
  classical
  let xs := i ::ᵥ old ::ᵥ ps
  let get (slot : Nat) := unaryAfter (field slot) currentKey
  let typ (slot : Nat) := unaryAfter Ty (get slot)
  let hd := unaryAfter Head (get 0)
  let ar := unaryAfter Arrow (binaryAfter fieldCons (get 0) (unaryAfter Ann (get 1)))
  let term (slot : Nat) := typeAtChild (get slot)
  let args (slot : Nat) := listAtChild (get slot)
  have read (slot tag : Nat) (fs : List Nat) (seen : unpackNode (i+1) = some (tag,fs)) :
      evaluate (get slot) xs = fs.getD slot 0 := fieldValue i old slot tag ps fs seen
  have stored (slot tag : Nat) (fs : List Nat) (seen : unpackNode (i+1) = some (tag,fs)) :
      evaluate (typ slot) xs = (guardStoredType w (fs.getD slot 0)).toNat := by
    change evaluate (unaryAfter Ty (get slot)) xs = _
    rw [unaryValue,read slot tag fs seen,typeFit]
  have head (tag : Nat) (fs : List Nat) (seen : unpackNode (i+1) = some (tag,fs)) :
      evaluate hd xs = (guardStoredHead w (fs.getD 0 0)).toNat := by
    change evaluate (unaryAfter Head (get 0)) xs = _
    rw [unaryValue,read 0 tag fs seen,headFit]
  have direction (fs : List Nat) (seen : unpackNode (i+1) = some (2,fs)) :
      evaluate ar xs = (guardArrow w (arrow (fs.getD 0 0) (annotations (fs.getD 1 0)).1)).toNat := by
    change evaluate (unaryAfter Arrow (binaryAfter fieldCons (get 0) (unaryAfter Ann (get 1)))) xs = _
    rw [unaryValue,binaryValue,read 0 2 fs seen,unaryValue,read 1 2 fs seen,consValue]
    rw [show run Ann (fs.getD 1 0) = (annotations (fs.getD 1 0)).1 from ann _]
    exact arrowFit _
  have tval (slot tag : Nat) (fs : List Nat) (seen : unpackNode (i+1) = some (tag,fs))
      (inside : fs.getD slot 0 ∈ fs) :
      evaluate (term slot) xs = (guardColumns w (fs.getD slot 0)).1.toNat := by
    have small := Nat.lt_succ_iff.mp (fieldBelow seen inside)
    exact typeEarlier w R (get slot) i (fs.getD slot 0) ps (read slot tag fs seen) small
      (earlier _ small)
  have aval (slot tag : Nat) (fs : List Nat) (seen : unpackNode (i+1) = some (tag,fs))
      (inside : fs.getD slot 0 ∈ fs) :
      evaluate (args slot) xs = (guardColumns w (fs.getD slot 0)).2.toNat := by
    have small := Nat.lt_succ_iff.mp (fieldBelow seen inside)
    exact listEarlier w R (get slot) i (fs.getD slot 0) ps (read slot tag fs seen) small
      (earlier _ small)
  change evaluate (rawConstructorRows (constantZero 4) ![typ 0,typ 0,
    conjunction (typ 0) (conjunction ar (term 1)),
    typ 0,conjunction hd (args 1),
    conjunction hd (conjunction (typ 1) (conjunction (args 3) (args 4))),
    conjunction (typ 0) (conjunction (typ 1) (conjunction (term 2) (term 3)))]) xs = _
  simp only [rawConstructorRows,xs,branchAtHeader]
  by_cases h0 : HeaderWitness 0 2 (i+1)
  · rw [if_pos h0]
    obtain ⟨fs,seen,len⟩ := h0
    rcases fs with _ | ⟨t,_ | ⟨k,_ | ⟨bad,rest⟩⟩⟩
    all_goals try simp at len
    simp only [expectedGuardTerm,seen]
    change evaluate (typ 0) xs = (guardStoredType w t).toNat
    exact stored 0 0 [t,k] seen
  rw [if_neg h0]
  by_cases h1 : HeaderWitness 1 2 (i+1)
  · rw [if_pos h1]
    obtain ⟨fs,seen,len⟩ := h1
    rcases fs with _ | ⟨t,_ | ⟨k,_ | ⟨bad,rest⟩⟩⟩
    all_goals try simp at len
    simp only [expectedGuardTerm,seen]
    change evaluate (typ 0) xs = (guardStoredType w t).toNat
    exact stored 0 1 [t,k] seen
  rw [if_neg h1]
  by_cases h2 : HeaderWitness 2 2 (i+1)
  · rw [if_pos h2]
    obtain ⟨fs,seen,len⟩ := h2
    rcases fs with _ | ⟨d,_ | ⟨q,_ | ⟨bad,rest⟩⟩⟩
    all_goals try simp at len
    simp only [expectedGuardTerm,seen]
    exact andValue _ _ xs _ _ (stored 0 2 [d,q] seen)
      (andValue _ _ xs _ _ (direction [d,q] seen) (tval 1 2 [d,q] seen (by simp)))
  rw [if_neg h2]
  by_cases h3 : HeaderWitness 3 1 (i+1)
  · rw [if_pos h3]
    obtain ⟨fs,seen,len⟩ := h3
    rcases fs with _ | ⟨t,_ | ⟨bad,rest⟩⟩
    all_goals try simp at len
    simp only [expectedGuardTerm,seen]
    change evaluate (typ 0) xs = (guardStoredType w t).toNat
    exact stored 0 3 [t] seen
  rw [if_neg h3]
  by_cases h4 : HeaderWitness 4 2 (i+1)
  · rw [if_pos h4]
    obtain ⟨fs,seen,len⟩ := h4
    rcases fs with _ | ⟨f,_ | ⟨bs,_ | ⟨bad,rest⟩⟩⟩
    all_goals try simp at len
    simp only [expectedGuardTerm,seen]
    exact andValue _ _ xs _ _ (head 4 [f,bs] seen) (aval 1 4 [f,bs] seen (by simp))
  rw [if_neg h4]
  by_cases h5 : HeaderWitness 5 5 (i+1)
  · rw [if_pos h5]
    obtain ⟨fs,seen,len⟩ := h5
    rcases fs with _ | ⟨f,_ | ⟨t,_ | ⟨m,_ | ⟨bs,_ | ⟨es,_ | ⟨bad,rest⟩⟩⟩⟩⟩⟩
    all_goals try simp at len
    simp only [expectedGuardTerm,seen]
    let fs := [f,t,m,bs,es]
    exact andValue _ _ xs _ _ (head 5 fs seen)
      (andValue _ _ xs _ _ (stored 1 5 fs seen)
        (andValue _ _ xs _ _ (aval 3 5 fs seen (by simp [fs])) (aval 4 5 fs seen (by simp [fs]))))
  rw [if_neg h5]
  by_cases h6 : HeaderWitness 6 4 (i+1)
  · rw [if_pos h6]
    obtain ⟨fs,seen,len⟩ := h6
    rcases fs with _ | ⟨d,_ | ⟨c,_ | ⟨f,_ | ⟨a,_ | ⟨bad,rest⟩⟩⟩⟩⟩
    all_goals try simp at len
    simp only [expectedGuardTerm,seen]
    let fs := [d,c,f,a]
    exact andValue _ _ xs _ _ (stored 0 6 fs seen)
      (andValue _ _ xs _ _ (stored 1 6 fs seen)
        (andValue _ _ xs _ _ (tval 2 6 fs seen (by simp [fs])) (tval 3 6 fs seen (by simp [fs]))))
  rw [if_neg h6]
  exact (rejectHeaders w (i+1) h0 h1 h2 h3 h4 h5 h6).symm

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

private theorem argsAtStage (w : Option Window) (R : Program 4) (i : Nat) (ps : List.Vector Nat 2)
    (earlier : ∀ q ≤ i, evaluate (scratchRow guardBase R) (q ::ᵥ ps) = codeAt w q) :
    let old := evaluate (scratchTable guardBase R) (i ::ᵥ ps)
    evaluate argsGuardStage (i ::ᵥ old ::ᵥ ps) = (expectedGuardArgs w (i+1)).toNat := by
  intro old
  let xs := i ::ᵥ old ::ᵥ ps
  rw [argsGuardStage,evalBranch,unaryValue,keyValue]
  cases cell : chosenCell (i+1) with
  | none =>
    have no := (cellIsBit (i+1)).resolve_right (noFlagOfNone cell)
    have empty := (allInput.2 i).symm.trans cell
    rw [if_pos no]
    simp only [expectedGuardArgs,empty,Option.any_none]
    rfl
  | some p =>
    obtain ⟨h,t⟩ := p
    have flag := flagOfCell cell
    have ok := (allInput.2 i).symm.trans cell
    have code := codeOfCell cell
    have hb : h ≤ i := Nat.lt_succ_iff.mp (by
      change _ < i+1
      rw [code]
      exact Nat.lt_succ_of_le (Nat.le_add_left h ((h+t)*(h+t))))
    have tb : t ≤ i := Nat.lt_succ_iff.mp (by
      change _ < i+1
      rw [code]
      exact Nat.lt_succ_of_le (tailBound h t))
    have reading := headTailOfCell cell
    let pa := unaryAfter cellHead currentKey
    let pb := unaryAfter cellTail currentKey
    have hRead : evaluate pa xs = h := by simp only [pa,xs,unaryValue,keyValue,reading.1]
    have tRead : evaluate pb xs = t := by simp only [pb,xs,unaryValue,keyValue,reading.2]
    rw [flag,if_neg (by decide : (1 : Nat) ≠ 0)]
    simp only [expectedGuardArgs,ok,Option.any_some]
    exact andValue _ _ xs _ _ (typeEarlier w R pa i h ps hRead hb (earlier h hb))
      (listEarlier w R pb i t ps tRead tb (earlier t tb))

private theorem rowAt (w : Option Window) (Ann Ty Head Arrow : Program 1)
    (ann : AnnotationTypeFit Ann)
    (typeFit : ∀ q, run Ty q = (guardStoredType w q).toNat)
    (headFit : ∀ q, run Head q = (guardStoredHead w q).toNat)
    (arrowFit : ∀ q, run Arrow q = (guardArrow w q).toNat)
    (ps : List.Vector Nat 2) (q : Nat) :
    evaluate (scratchRow guardBase (guardStage Ann Ty Head Arrow)) (q ::ᵥ ps) = codeAt w q := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    cases q with
    | zero =>
      rw [rowZero]
      change evaluate fieldCons (List.Vector.ofFn (fun i : Fin 2 =>
        evaluate ((![constantZero 2,constantOne 2] : Fin 2 → Program 2) i) ps)) = _
      rw [vectorTwo]
      change evaluate fieldCons (0 ::ᵥ 1 ::ᵥ nil) = _
      rw [consValue]
      cases w <;> rfl
    | succ i =>
      rw [rowSucc]
      let R := guardStage Ann Ty Head Arrow
      change evaluate (binaryAfter fieldCons (termGuardStage Ann Ty Head Arrow) argsGuardStage)
        (i ::ᵥ evaluate (scratchTable guardBase R) (i ::ᵥ ps) ::ᵥ ps) = _
      rw [binaryValue,consValue,
        termAtStage w Ann Ty Head Arrow ann typeFit headFit arrowFit i ps
          (fun n hn => ih n (Nat.lt_succ_of_le hn)),
        argsAtStage w R i ps (fun n hn => ih n (Nat.lt_succ_of_le hn))]
      have exactRow := exact_GuardSourceRecurrence w (i+1)
      change _ = pair (guardColumns w (i+1)).1.toNat (guardColumns w (i+1)).2.toNat + 1
      rw [exactRow]

private theorem selectedRows (w : Option Window) (Ann Ty Head Arrow : Program 1)
    (ann : AnnotationTypeFit Ann)
    (typeFit : ∀ q, run Ty q = (guardStoredType w q).toNat)
    (headFit : ∀ q, run Head q = (guardStoredHead w q).toNat)
    (arrowFit : ∀ q, run Arrow q = (guardArrow w q).toNat) :
    (∀ q, run (termGuard Ann Ty Head Arrow) q = (guardColumns w q).1.toNat) ∧
    (∀ q, run (argsGuard Ann Ty Head Arrow) q = (guardColumns w q).2.toNat) := by
  have read (q : Nat) : run (guardRow Ann Ty Head Arrow) q = codeAt w q := by
    unfold run guardRow
    have tape : (List.Vector.ofFn fun j : Fin 3 =>
      evaluate ((![.projection 0,constantZero 1,constantZero 1] : Fin 3 → Program 1) j) (q ::ᵥ nil)) =
      q ::ᵥ 0 ::ᵥ 0 ::ᵥ nil := by
      apply List.Vector.ext
      intro j
      rw [List.Vector.get_ofFn]
      exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun k => Fin.elim0 k))) j
    rw [evaluate,tape]
    exact rowAt w Ann Ty Head Arrow ann typeFit headFit arrowFit _ q
  constructor
  · intro q
    rw [termGuard,applyValue,read]
    exact (headTailOfCell (cellAt (guardColumns w q).1.toNat (guardColumns w q).2.toNat)).1
  · intro q
    rw [argsGuard,applyValue,read]
    exact (headTailOfCell (cellAt (guardColumns w q).1.toNat (guardColumns w q).2.toNat)).2

theorem exact_StructuralSyntaxFit : StructuralSyntaxFit := by
  intro Ann TV HV ann ty head
  apply selectedRows none Ann TV HV (constantOne 1) ann
  · intro q
    simpa only [guardStoredType,Option.all_none,Bool.and_true] using (show run TV q = _ from ty q)
  · intro q
    simpa only [guardStoredHead,Option.all_none,Bool.and_true] using (show run HV q = _ from head q)
  · intro q
    rfl

theorem exact_StructuralAdmissionFit : StructuralAdmissionFit := by
  intro s Ann TV HV ann ty head
  let types := s.window.1
  let heads := s.window.2
  apply selectedRows (some s.window) Ann (conjunction TV (literalMember types))
    (conjunction HV (literalMember heads)) (literalMember types) ann
  · intro q
    exact andValue TV (literalMember types) (q ::ᵥ nil) _ _ (ty q) (memValue types q)
  · intro q
    exact andValue HV (literalMember heads) (q ::ᵥ nil) _ _ (head q) (memValue heads q)
  · intro q
    exact memValue types q

#print axioms exact_StructuralSyntaxFit
#print axioms exact_StructuralAdmissionFit

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmissionNumericProofV1
