module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesPackedProofV1
import LogicLineages.PersistentMarking.NumberedWindowHeadDeclarationPrograms
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchProgramControlProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeArityEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowAtomicRawStepFieldProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairEvaluationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceCalibrationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestEvaluationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanEvaluationProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsMarkLeafNumericProofV1

open LogicLineages.ComputabilityKnowledge GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalAcceptance (conjunction constantZero)
open ID1Completion.InternalAcceptanceCalibrationProof (actualConjunctionEvaluation)
open ID1Completion.InternalEqualityTest (equalityTest predecessor)
open ID1Completion.InternalEqualityTestEvaluationProof
  (vectorOne vectorTwo exactEqualityEvaluation exactPredecessorEvaluation)
open ID1Completion.InternalLessThan (ltTest)
open ID1Completion.InternalLessThanEvaluationProof (exactLessThanEvaluation)
open NumberedWindowAnnotationAlgorithm (declaration)
open NumberedWindowFieldAlgorithm (pack packNode unpack unpackNode)
open NumberedWindowHeadDeclarationPrograms (declarationPrim)
open NumberedWindowInternalAuxExchangeMemoStepTargets (TermSyntaxCalibrated)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeDispatchProgramControlProof (literalEvaluation)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalLiteralRootDispatchNumericProof (guard exact_LiteralRootGuard)
open NumberedWindowInternalSparsePathEnvelope (field run nodeGood)
open NumberedWindowInternalSparsePathEnvelopeArityEvaluationProof (nodeArity)
open NumberedWindowAtomicRawStepFieldProof (codeOfNode)
open NumberedWindowInternalSparseRawFunctionFrame (onRaw frameSlot)
open NumberedWindowInternalSparsePairEvaluationProof (consValue)
open NumberedWindowPairAlgorithm (pair decode)
open NumberedWindowRootDispatchAlgorithm (Rules parts)
open NumberedWindowSyntaxAlgorithm (syntaxBits termNext termParts)
open Paper16AccessibilityMilestoneConstructorCoordinatesPackedProofV1 (fieldPacked)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkTargetsV1 (markSource numberedSource)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1

theorem exact_LiteralHeadResultProgram : ∃ D : Program 1, literalHeadResult D :=
  (Proof.unaryCorrespondence (fun f => (declaration f).1)).mp (Primrec.fst.comp declarationPrim)

private theorem compOne {n : Nat} (f : Program 1) (p : Program n) (xs : List.Vector Nat n) :
    evaluate (.composition f ![p]) xs = run f (evaluate p xs) := by
  rw [evaluate,vectorOne] <;> rfl

private theorem compTwo {n : Nat} (f : Program 2) (p q : Program n) (xs : List.Vector Nat n) :
    evaluate (.composition f ![p,q]) xs = evaluate f (evaluate p xs ::ᵥ evaluate q xs ::ᵥ nil) := by
  rw [evaluate,vectorTwo] <;> rfl

private theorem band (p q : Program 3) (xs : List.Vector Nat 3) :
    evaluate (conjunction p q) xs = 1 ↔ evaluate p xs = 1 ∧ evaluate q xs = 1 := by
  rw [actualConjunctionEvaluation]
  by_cases h : evaluate p xs = 1 ∧ evaluate q xs = 1 <;> simp [h]

private theorem nodeCode (n tag : Nat) (fields : List Nat)
    (view : unpackNode n = some (tag,fields)) : n = packNode tag fields :=
  codeOfNode view

private theorem onRawValue (p : Program 1) (side : Fin 3) (xs : List.Vector Nat 3) :
    evaluate (onRaw p side) xs = run p (xs.get side) := by
  unfold onRaw run
  rw [evaluate,vectorOne] <;> rfl

private theorem sourceShape (tag arity q w r : Nat) :
    evaluate (onRaw (nodeGood (literal 1 tag) arity) 0) (q ::ᵥ w ::ᵥ r ::ᵥ nil) = 1 ↔
      ∃ fs, unpackNode q = some (tag,fs) ∧ fs.length = arity := by
  rw [onRawValue]
  exact nodeArity (literal 1 tag) arity q tag (literalEvaluation 1 tag (q ::ᵥ nil))

private theorem numberedValue (head ty label bs es : Program 3) (xs : List.Vector Nat 3) :
    evaluate (emitNumbered head ty label bs es) xs =
      packNode 5 [evaluate head xs,evaluate ty xs,evaluate label xs,evaluate bs xs,evaluate es xs] := by
  have cons (p q : Program 3) : evaluate (consOf p q) xs = pair (evaluate p xs) (evaluate q xs) + 1 := by
    unfold consOf
    rw [evaluate,vectorTwo]
    exact consValue _ _
  have zero : evaluate (constantZero 3) xs = 0 := rfl
  simp only [emitNumbered,cons,literalEvaluation,zero,packNode,pack]

private theorem rootCodeAccept (p : Program 3) (q w r : Nat) :
    evaluate (rootExpected p) (q ::ᵥ w ::ᵥ r ::ᵥ nil) = 1 ↔
      evaluate p (q ::ᵥ w ::ᵥ r ::ᵥ nil) = r := by
  rw [rootExpected,compTwo,exactEqualityEvaluation]
  change (if evaluate p (q ::ᵥ w ::ᵥ r ::ᵥ nil) = r then 1 else 0) = (1 : Nat) ↔ _
  split <;> simp_all

private theorem frameAt (n : Nat) (side : Fin 3) (xs : List.Vector Nat 3) (tag : Nat) (fs : List Nat)
    (raw : xs.get side = packNode tag fs) :
    evaluate (frameSlot n side) xs = (fs.drop n).headD 0 := by
  rw [frameSlot,onRawValue,raw,fieldPacked]

private theorem markSourceCode (D : Program 1) (fit : literalHeadResult D) (f bs k r : Nat) :
    evaluate (markResult D) (packNode 4 [f,bs] ::ᵥ packNode 0 [k] ::ᵥ r ::ᵥ nil) =
      packNode 5 [f,(declaration f).1,k,bs,0] := by
  let xs := packNode 4 [f,bs] ::ᵥ packNode 0 [k] ::ᵥ r ::ᵥ nil
  have hf : evaluate (frameSlot 0 0) xs = f := frameAt 0 0 xs 4 [f,bs] rfl
  have hb : evaluate (frameSlot 1 0) xs = bs := frameAt 1 0 xs 4 [f,bs] rfl
  have hk : evaluate (frameSlot 0 1) xs = k := frameAt 0 1 xs 0 [k] rfl
  have hz : evaluate (constantZero 3) xs = 0 := rfl
  have liftDecl : ∀ n, run D n = (declaration n).1 := fit
  change evaluate (markResult D) xs = _
  rw [markResult,numberedValue,compOne,hf,hb,hk,hz,liftDecl]

private theorem lowerSourceCode (f t k bs es w r : Nat) :
    evaluate lowerResult (packNode 5 [f,t,k,bs,es] ::ᵥ w ::ᵥ r ::ᵥ nil) =
      packNode 5 [f,t,k.pred,bs,es] := by
  let fields := [f,t,k,bs,es]
  let xs := packNode 5 fields ::ᵥ w ::ᵥ r ::ᵥ nil
  have hf : evaluate (frameSlot 0 0) xs = f := frameAt 0 0 xs 5 fields rfl
  have ht : evaluate (frameSlot 1 0) xs = t := frameAt 1 0 xs 5 fields rfl
  have hk : evaluate (frameSlot 2 0) xs = k := frameAt 2 0 xs 5 fields rfl
  have hb : evaluate (frameSlot 3 0) xs = bs := frameAt 3 0 xs 5 fields rfl
  have he : evaluate (frameSlot 4 0) xs = es := frameAt 4 0 xs 5 fields rfl
  have pred (n : Nat) : run predecessor n = n.pred := exactPredecessorEvaluation n
  change evaluate lowerResult xs = _
  rw [lowerResult,numberedValue,compOne,hf,ht,hk,hb,he,pred]

private theorem positiveSourceCode (f t k bs es w r : Nat) :
    evaluate positiveLabel (packNode 5 [f,t,k,bs,es] ::ᵥ w ::ᵥ r ::ᵥ nil) = 1 ↔ k ≠ 0 := by
  rw [positiveLabel,compTwo,exactLessThanEvaluation]
  change (if 0 < run (field 2) (packNode 5 [f,t,k,bs,es]) then 1 else 0) = (1 : Nat) ↔ _
  rw [fieldPacked]
  change (if 0 < k then 1 else 0) = (1 : Nat) ↔ _
  by_cases h : k = 0 <;> simp [h, Nat.pos_of_ne_zero]

private theorem arityOrdinary (q : Nat) (fs : List Nat)
    (view : unpackNode q = some (4,fs)) (valid : (syntaxBits q).1 = true) :
    ∃ f bs, fs = [f,bs] := by
  have check := valid
  simp only [syntaxBits,termNext,view,Option.any] at check
  rcases fs with _ | ⟨f,_ | ⟨bs,_ | ⟨x,rest⟩⟩⟩ <;> simp [termParts] at check
  exact ⟨f,bs,rfl⟩

private theorem arityNumbered (q : Nat) (fs : List Nat)
    (view : unpackNode q = some (5,fs)) (valid : (syntaxBits q).1 = true) :
    ∃ f t k bs es, fs = [f,t,k,bs,es] := by
  have check := valid
  simp only [syntaxBits,termNext,view,Option.any] at check
  rcases fs with _ | ⟨f,_ | ⟨t,_ | ⟨k,_ | ⟨bs,_ | ⟨es,_ | ⟨x,rest⟩⟩⟩⟩⟩⟩ <;>
    simp [termParts] at check
  exact ⟨f,t,k,bs,es,rfl⟩

private theorem markPositive (rules : Rules) (fit : rules.mark = NumberedWindowMarkRootAlgorithm.mark)
    (V D : Program 1) (vFit : TermSyntaxCalibrated V) (dFit : literalHeadResult D)
    (q w r : Nat) (fs : List Nat) (view : unpackNode w = some (0,fs)) :
    evaluate (replaceMarkLeaf V D) (q ::ᵥ w ::ᵥ r ::ᵥ nil) = 1 ↔ parts rules q r 0 fs = true := by
  let xs := q ::ᵥ w ::ᵥ r ::ᵥ nil
  change evaluate (replaceMarkLeaf V D) xs = 1 ↔ _
  rw [replaceMarkLeaf,band,band,band,band,onRawValue,onRawValue]
  change run V q = 1 ∧ run V r = 1 ∧ evaluate (guard 0 1) xs = 1 ∧
    evaluate markSource xs = 1 ∧ evaluate (rootExpected (markResult D)) xs = 1 ↔ _
  rw [vFit q,vFit r]
  rcases fs with _ | ⟨k,_ | ⟨x,rest⟩⟩
  · constructor
    · rintro ⟨_,_,cert,_⟩
      obtain ⟨values,same,len⟩ := (exact_LiteralRootGuard 0 1 q w r).mp cert
      rw [view] at same
      cases same
      cases len
    · intro h; cases h
  · have cert := (exact_LiteralRootGuard 0 1 q w r).mpr ⟨[k],view,rfl⟩
    have witnessCode := nodeCode w 0 [k] view
    constructor
    · rintro ⟨qGood,rGood,_,source,result⟩
      obtain ⟨fields,qView,_⟩ := (sourceShape 4 2 q w r).mp source
      have qSyntax : (syntaxBits q).1 = true := by cases h : (syntaxBits q).1 <;> simp_all
      have rSyntax : (syntaxBits r).1 = true := by cases h : (syntaxBits r).1 <;> simp_all
      obtain ⟨f,bs,rfl⟩ := arityOrdinary q fields qView qSyntax
      have qCode := nodeCode q 4 [f,bs] qView
      have chosen := (rootCodeAccept (markResult D) q w r).mp result
      rw [qCode,witnessCode,markSourceCode D dFit] at chosen
      simpa [parts,fit,NumberedWindowMarkRootAlgorithm.mark,NumberedWindowMarkRootAlgorithm.guarded,
        NumberedWindowMarkRootAlgorithm.markBody,qSyntax,rSyntax,qView] using chosen
    · intro active
      simp only [parts,fit,NumberedWindowMarkRootAlgorithm.mark,NumberedWindowMarkRootAlgorithm.guarded,
        Bool.and_eq_true,and_assoc] at active
      obtain ⟨qSyntax,rSyntax,matched⟩ := active
      cases qView : unpackNode q with
      | none => simp [qView] at matched
      | some p =>
        obtain ⟨tag,fields⟩ := p
        simp only [qView,Option.any,NumberedWindowMarkRootAlgorithm.markBody,Bool.and_eq_true,
          beq_iff_eq] at matched
        obtain ⟨rfl,result⟩ := matched
        obtain ⟨f,bs,rfl⟩ := arityOrdinary q fields qView qSyntax
        have qCode := nodeCode q 4 [f,bs] qView
        refine ⟨by simp [qSyntax],by simp [rSyntax],cert,
          (sourceShape 4 2 q w r).mpr ⟨[f,bs],qView,rfl⟩,?_⟩
        apply (rootCodeAccept _ q w r).mpr
        rw [qCode,witnessCode,markSourceCode D dFit]
        exact result
  · constructor
    · rintro ⟨_,_,cert,_⟩
      obtain ⟨values,same,len⟩ := (exact_LiteralRootGuard 0 1 q w r).mp cert
      rw [view] at same
      cases same
      simp at len
    · intro h; cases h

private theorem lowerPositive (rules : Rules) (fit : rules.lower = NumberedWindowMarkRootAlgorithm.lower)
    (V : Program 1) (vFit : TermSyntaxCalibrated V)
    (q w r : Nat) (fs : List Nat) (view : unpackNode w = some (1,fs)) :
    evaluate (replaceLowerLeaf V) (q ::ᵥ w ::ᵥ r ::ᵥ nil) = 1 ↔ parts rules q r 1 fs = true := by
  let xs := q ::ᵥ w ::ᵥ r ::ᵥ nil
  change evaluate (replaceLowerLeaf V) xs = 1 ↔ _
  rw [replaceLowerLeaf,band,band,band,band,band,onRawValue,onRawValue]
  change run V q = 1 ∧ run V r = 1 ∧ evaluate (guard 1 0) xs = 1 ∧
    evaluate numberedSource xs = 1 ∧ evaluate positiveLabel xs = 1 ∧
      evaluate (rootExpected lowerResult) xs = 1 ↔ _
  rw [vFit q,vFit r]
  cases fs with
  | nil =>
    have cert := (exact_LiteralRootGuard 1 0 q w r).mpr ⟨[],view,rfl⟩
    constructor
    · rintro ⟨qGood,rGood,_,source,nonzero,result⟩
      obtain ⟨fields,qView,_⟩ := (sourceShape 5 5 q w r).mp source
      have qSyntax : (syntaxBits q).1 = true := by cases h : (syntaxBits q).1 <;> simp_all
      have rSyntax : (syntaxBits r).1 = true := by cases h : (syntaxBits r).1 <;> simp_all
      obtain ⟨f,t,k,bs,es,rfl⟩ := arityNumbered q fields qView qSyntax
      have qCode := nodeCode q 5 [f,t,k,bs,es] qView
      have chosen := (rootCodeAccept lowerResult q w r).mp result
      rw [qCode,lowerSourceCode] at chosen
      change evaluate positiveLabel (q ::ᵥ w ::ᵥ r ::ᵥ nil) = 1 at nonzero
      rw [qCode,positiveSourceCode] at nonzero
      have chosen' : packNode 5 [f,t,k-1,bs,es] = r := by
        simpa only [Nat.pred_eq_sub_one] using chosen
      simp [parts,fit,NumberedWindowMarkRootAlgorithm.lower,NumberedWindowMarkRootAlgorithm.guarded,
        NumberedWindowMarkRootAlgorithm.lowerBody,qSyntax,rSyntax,qView,nonzero,chosen']
    · intro active
      simp only [parts,fit,NumberedWindowMarkRootAlgorithm.lower,NumberedWindowMarkRootAlgorithm.guarded,
        Bool.and_eq_true,and_assoc] at active
      obtain ⟨qSyntax,rSyntax,matched⟩ := active
      cases qView : unpackNode q with
      | none => simp [qView] at matched
      | some p =>
        obtain ⟨tag,fields⟩ := p
        simp only [qView,Option.any,NumberedWindowMarkRootAlgorithm.lowerBody,Bool.and_eq_true,
          beq_iff_eq,bne_iff_ne,and_assoc] at matched
        obtain ⟨rfl,nonzero,result⟩ := matched
        obtain ⟨f,t,k,bs,es,rfl⟩ := arityNumbered q fields qView qSyntax
        have qCode := nodeCode q 5 [f,t,k,bs,es] qView
        refine ⟨by simp [qSyntax],by simp [rSyntax],cert,
          (sourceShape 5 5 q w r).mpr ⟨[f,t,k,bs,es],qView,rfl⟩,?_,?_⟩
        · change evaluate positiveLabel (q ::ᵥ w ::ᵥ r ::ᵥ nil) = 1
          rw [qCode,positiveSourceCode]
          exact nonzero
        · apply (rootCodeAccept _ q w r).mpr
          rw [qCode,lowerSourceCode]
          exact result
  | cons k ks =>
    constructor
    · rintro ⟨_,_,cert,_⟩
      obtain ⟨values,same,len⟩ := (exact_LiteralRootGuard 1 0 q w r).mp cert
      rw [view] at same
      cases same
      simp at len
    · intro h; cases h

private theorem ofBit (p q : Program 3) (xs : List.Vector Nat 3) (b : Bool)
    (check : evaluate (conjunction p q) xs = 1 ↔ b = true) :
    evaluate (conjunction p q) xs = b.toNat := by
  cases b with
  | false =>
    rw [actualConjunctionEvaluation]
    by_cases h : evaluate p xs = 1 ∧ evaluate q xs = 1
    · exact False.elim (Bool.false_ne_true (check.mp ((band p q xs).mpr h)))
    · simp [h]
  | true => exact check.mpr rfl

theorem exact_OriginalMarkLowerLeafFit : OriginalMarkLowerLeafFit := by
  intro rules V D leaves mark lower vFit dFit old tag q w r fs view
  rcases tag with _ | _ | tag
  · simp only [forwardLabelLeaf,if_pos rfl]
    apply ofBit
    exact markPositive rules mark V D vFit dFit q w r fs view
  · simp only [forwardLabelLeaf,Nat.one_ne_zero,if_neg,if_pos rfl]
    apply ofBit
    exact lowerPositive rules lower V vFit q w r fs view
  · rw [forwardLabelLeaf,if_neg (by omega),if_neg (by omega)]
    exact old _ q w r fs view

#print axioms exact_LiteralHeadResultProgram
#print axioms exact_OriginalMarkLowerLeafFit

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsMarkLeafNumericProofV1
