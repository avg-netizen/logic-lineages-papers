module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFramesTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFocusNumericProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextMemberFramesNumericProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusMembersNumericProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameNumericASTProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeCellEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeArityEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserNumericChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchProgramControlProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationStepPeelEvaluationSupportProof

/-! Frozen target SHA-256 `0ac905def67016ed5d513529ae8abe95ab1c037a8547db689dbbb45c3a212436`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFramesProofV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program evaluate)
open LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion
open InternalAcceptance (branch constantZero)
open InternalAcceptanceCalibrationProof (evalBranch)
open InternalEqualityTestEvaluationProof (vectorOne vectorTwo vectorThree)
open InternalApplicationStepPeelEvaluationSupportProof (conjunctionEvaluation)
open List.Vector
open NumberedWindowFieldAlgorithm (pack unpack unpackNode)
open NumberedWindowPairAlgorithm (pair)
open NumberedWindowRawContextAlgorithm (Frame focus)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeDispatchProgramControlProof (literalEvaluation compositeTwo)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalSparseFieldCell (cellHead cellTail)
open NumberedWindowInternalSparseFieldParserNumericChecks (exact_OriginalUnpackCases)
open NumberedWindowInternalSparsePairEvaluationProof (consValue)
open NumberedWindowInternalSparsePathEnvelope (run nodeGood)
open NumberedWindowInternalSparsePathEnvelopeArityEvaluationProof (nodeArity)
open NumberedWindowInternalSparsePathEnvelopeCellEvaluationProof (cellAt headTailOfCell)
open NumberedWindowInternalSparseRawFunctionFrame (onRaw frameSlot encodeFrame)
open NumberedWindowInternalSparseRawFunctionFrameNumericASTProof (tape atSlot)
open NumberedWindowInternalSparseRawTick (fallbackValue)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusMembersTargetsV1 (focusChecked)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusMembersNumericProofV1 (exact_FocusMemberCalibration)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusProofV1 (exact_ContextFocusCalibration)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusTargetsV1 (encodePair)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFrameTargetsV1 (frameFields frameWitness emitChildren)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextMemberFramesNumericProofV1
  (exact_CompleteMemberFramesCalibration)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextMemberFramesTargetsV1
  (pairedWith childFrameWith constructorFrameWith completeMemberFrames framesWith)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFocusTargetsV1 (typedFocus)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFocusNumericTargetsV1 (filteredFocus)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFocusNumericProofV1 (exact_TypedFocusEvaluation)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFramesTargetsV1

private theorem unpackPack (xs : List Nat) : unpack (pack xs) = some xs := by
  induction xs with
  | nil => exact exact_OriginalUnpackCases.1
  | cons h t ih =>
    change unpack (pair h (pack t) + 1) = some (h :: t)
    rw [exact_OriginalUnpackCases.2.2,ih]
    rfl

private theorem frameInjective : Function.Injective encodeFrame := by
  intro l r eq
  cases l with
  | none => cases r <;> simp [encodeFrame] at eq ⊢
  | some left =>
    obtain ⟨a,k,b⟩ := left
    cases r with
    | none => simp [encodeFrame] at eq
    | some right =>
      obtain ⟨p,j,q⟩ := right
      have packs : pack [a,k,b] = pack [p,j,q] := Nat.succ.inj eq
      have rows : [a,k,b] = [p,j,q] :=
        Option.some.inj (by simpa only [unpackPack] using congrArg unpack packs)
      simp only [List.cons.injEq, and_true] at rows
      rcases rows with ⟨rfl,rfl,rfl⟩
      rfl

private theorem emit (a k b : Nat) :
    evaluate emitChildren ((pair a b+1) ::ᵥ k ::ᵥ nil) = encodeFrame (some (a,k,b)) := by
  have fields := headTailOfCell (cellAt a b)
  have cellValue (p : Program 1) : evaluate (.composition p ![.projection 0])
      ((pair a b+1) ::ᵥ k ::ᵥ nil) = run p (pair a b+1) := by
    rw [evaluate,vectorOne]
    rfl
  have cons (p q : Program 2) (v : List.Vector Nat 2) :
      evaluate (consOf p q) v = pair (evaluate p v) (evaluate q v)+1 := by
    rw [consOf,compositeTwo]
    exact consValue _ _
  rw [emitChildren,evaluate,vectorOne]
  simp only [cons,cellValue,fields.1,fields.2]
  rfl

private theorem emitOptional (a : Option (Nat × Nat)) (w : Nat) :
    evaluate (branch (.projection 0) (constantZero 2) emitChildren) (encodePair a ::ᵥ w ::ᵥ nil) =
      encodeFrame (a.map (fun p => (p.1,w,p.2))) := by
  cases a with
  | none => rfl
  | some p =>
    obtain ⟨q,r⟩ := p
    rw [evalBranch]
    change (if pair q r + 1 = 0 then 0 else evaluate emitChildren ((pair q r+1) ::ᵥ w ::ᵥ nil)) = _
    rw [if_neg (Nat.succ_ne_zero _),emit]
    rfl

private theorem childEval (P : Program 3) (xs : List.Vector Nat 3)
    (slot : Nat) (out : Option (Nat × Nat))
    (selected : evaluate P (evaluate (frameSlot 0 1) xs ::ᵥ evaluate (frameSlot slot 0) xs ::ᵥ
      evaluate (frameSlot slot 2) xs ::ᵥ nil) = encodePair out) :
    evaluate (childFrameWith P slot) xs =
      encodeFrame (out.map (fun p => (p.1,evaluate (frameSlot 1 1) xs,p.2))) := by
  let reads : Fin 3 → Program 3 := ![frameSlot 0 1,frameSlot slot 0,frameSlot slot 2]
  have paired : evaluate (pairedWith P slot) xs = encodePair out := by
    change evaluate P (List.Vector.ofFn (fun i => evaluate (reads i) xs)) = _
    rw [vectorThree]
    exact selected
  let children : Fin 2 → Program 3 := ![pairedWith P slot,frameSlot 1 1]
  change evaluate (branch (.projection 0) (constantZero 2) emitChildren)
    (List.Vector.ofFn (fun i => evaluate (children i) xs)) = _
  rw [vectorTwo]
  change evaluate (branch (.projection 0) (constantZero 2) emitChildren)
    (evaluate (pairedWith P slot) xs ::ᵥ evaluate (frameSlot 1 1) xs ::ᵥ nil) = _
  rw [paired]
  exact emitOptional out (evaluate (frameSlot 1 1) xs)

private theorem childFilter (Ann : Program 1) (slot : Nat)
    (xs : List.Vector Nat 3) (old : Option Frame)
    (previous : evaluate (childFrameWith focusChecked slot) xs = encodeFrame old) :
    evaluate (childFrameWith (typedFocus Ann) slot) xs = encodeFrame (old.filter (sameFrameType Ann)) := by
  let i := evaluate (frameSlot 0 1) xs
  let q := evaluate (frameSlot slot 0) xs
  let r := evaluate (frameSlot slot 2) xs
  let w := evaluate (frameSlot 1 1) xs
  let form := fun p : Nat × Nat => (p.1,w,p.2)
  have seen : evaluate focusChecked (i ::ᵥ q ::ᵥ r ::ᵥ nil) = encodePair (focus i q r) :=
    (exact_FocusMemberCalibration i q r).trans (exact_ContextFocusCalibration i q r)
  have original : old = (focus i q r).map form :=
    frameInjective (previous.symm.trans (childEval focusChecked xs slot (focus i q r) seen))
  have revised := childEval (typedFocus Ann) xs slot (filteredFocus Ann i q r)
    (exact_TypedFocusEvaluation Ann i q r)
  have reindex : (filteredFocus Ann i q r).map form = ((focus i q r).map form).filter (sameFrameType Ann) := by
    unfold filteredFocus
    cases focus i q r with
    | none => rfl
    | some p =>
      obtain ⟨a,b⟩ := p
      cases equal : (evaluate Ann (a ::ᵥ nil) == evaluate Ann (b ::ᵥ nil)) <;>
        simp [form,sameFrameType,Option.filter,equal]
  rw [original]
  exact revised.trans (congrArg encodeFrame reindex)

private theorem frameFilter (Ann : Program 1) (tag arity slot : Nat) (kept : List Nat)
    (xs : List.Vector Nat 3) (old : Option Frame)
    (previous : evaluate (constructorFrameWith focusChecked tag arity slot kept) xs = encodeFrame old) :
    evaluate (constructorFrameWith (typedFocus Ann) tag arity slot kept) xs =
      encodeFrame (old.filter (sameFrameType Ann)) := by
  simp only [constructorFrameWith,evalBranch] at previous ⊢
  by_cases guard : evaluate (frameFields tag arity kept) xs = 0
  · simp only [if_pos guard] at previous ⊢
    have no : old = none := frameInjective previous.symm
    rw [no]
    rfl
  · simp only [if_neg guard] at previous ⊢
    exact childFilter Ann slot xs old previous

private theorem witnessAccepts (tag q w r : Nat) :
    evaluate (frameWitness tag) (tape q w r) = 1 ↔
      (unpackNode w).any (fun p => p.1 == tag && p.2.length == 2) = true := by
  rw [frameWitness,atSlot]
  change run (nodeGood (literal 1 tag) 2) w = 1 ↔ _
  rw [nodeArity _ _ _ _ (literalEvaluation 1 tag (w ::ᵥ nil))]
  cases decoded : unpackNode w with
  | none => simp
  | some p =>
    rcases p with ⟨t,fields⟩
    simp only [Option.any,beq_iff_eq,Bool.and_eq_true]
    constructor
    · rintro ⟨ys, equal, length⟩
      have pair := Option.some.inj equal
      have first : t = tag := congrArg Prod.fst pair
      have second : fields = ys := congrArg Prod.snd pair
      exact ⟨first, by simpa only [second] using length⟩
    · rintro ⟨same, length⟩
      exact ⟨fields, by rw [same], length⟩

private theorem witnessZero (tag q w r : Nat) :
    evaluate (frameWitness tag) (tape q w r) = 0 ↔
      (unpackNode w).any (fun p => p.1 == tag && p.2.length == 2) = false := by
  have bit : evaluate (frameWitness tag) (tape q w r) = 0 ∨
      evaluate (frameWitness tag) (tape q w r) = 1 := by
    rw [frameWitness,atSlot]
    unfold run nodeGood
    rw [conjunctionEvaluation]
    split <;> simp
  rcases bit with zero | one
  · simp only [zero,true_iff]
    apply Bool.eq_false_iff.mpr
    intro yes
    exact Nat.zero_ne_one (zero.symm.trans ((witnessAccepts tag q w r).mpr yes))
  · simp only [one,Nat.one_ne_zero,false_iff]
    have yes := (witnessAccepts tag q w r).mp one
    rw [yes]
    decide

private theorem focusCases (q w r : Nat) :
    constructorFocusWitness w =
      !(decide (evaluate (frameWitness 2) (tape q w r) = 0) &&
        decide (evaluate (frameWitness 3) (tape q w r) = 0) &&
        decide (evaluate (frameWitness 4) (tape q w r) = 0)) := by
  have converted (tag : Nat) : decide (evaluate (frameWitness tag) (tape q w r) = 0) =
      decide ((unpackNode w).any (fun p => p.1 == tag && p.2.length == 2) = false) := by
    by_cases zero : evaluate (frameWitness tag) (tape q w r) = 0
    · simp only [zero, (witnessZero tag q w r).mp zero, decide_true]
    · have other : ¬ (unpackNode w).any (fun p => p.1 == tag && p.2.length == 2) = false :=
        fun no => zero ((witnessZero tag q w r).mpr no)
      simp [zero, other]
  rw [converted 2, converted 3, converted 4]
  unfold constructorFocusWitness
  cases unpackNode w with
  | none => rfl
  | some p =>
    obtain ⟨tag,fields⟩ := p
    rcases tag with _ | _ | _ | _ | _ | tag <;>
      rcases fields with _ | ⟨a,_ | ⟨b,_ | ⟨c,rest⟩⟩⟩ <;> rfl

set_option maxHeartbeats 900000 in
theorem exact_TypedConstructorFrameEvaluation : TypedConstructorFrameEvaluation := by
  intro Ann q w r
  let xs := tape q w r
  let old := fallbackValue q w r
  have previous : evaluate completeMemberFrames xs = encodeFrame old :=
    exact_CompleteMemberFramesCalibration q w r
  have witness := focusCases q w r
  change evaluate (typedConstructorFrames Ann) xs = encodeFrame (typedFallbackValue Ann q w r)
  simp only [typedConstructorFrames,completeMemberFrames,framesWith,evalBranch,typedFallbackValue,witness] at previous ⊢
  dsimp only [xs] at previous ⊢
  by_cases first : evaluate (frameWitness 2) (tape q w r) = 0
  · simp [first] at previous ⊢
    by_cases second : evaluate (frameWitness 3) (tape q w r) = 0
    · simp [second] at previous ⊢
      by_cases third : evaluate (frameWitness 4) (tape q w r) = 0
      · simpa [third] using previous
      · simp [third] at previous ⊢
        exact frameFilter Ann 5 5 4 [0,1,2,3] xs old previous
    · simp [second] at previous ⊢
      exact frameFilter Ann 5 5 3 [0,1,2,4] xs old previous
  · simp [first] at previous ⊢
    exact frameFilter Ann 4 2 1 [0] xs old previous

#print axioms exact_TypedConstructorFrameEvaluation
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFramesProofV1
