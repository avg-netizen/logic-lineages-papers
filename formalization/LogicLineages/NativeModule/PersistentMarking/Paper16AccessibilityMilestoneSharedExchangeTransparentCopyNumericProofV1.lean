module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentCopyGuardTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesPackedProofV1
import LogicLineages.ComputabilityKnowledge.GorbowVerifierNormalizationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceCalibrationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestEvaluationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanEvaluationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.NumberedMultisetNumericSupportProof
import LogicLineages.PersistentMarking.NumberedWindowAtomicRawStepFieldProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchProgramControlProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeArityEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameNumericASTProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipNumericChecks

/-! Frozen target SHA-256 `7135a09b4cf49c4e9cea22d10d42c5b54fdfd876929039900cd1098c9a711c91`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentCopyNumericProofV1

open LogicLineages.ComputabilityKnowledge GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering ID1Completion
open InternalAcceptance (conjunction constantZero)
open InternalAcceptanceCalibrationProof (actualConjunctionEvaluation evalBranch)
open InternalEqualityTest (equalityTest predecessor)
open InternalEqualityTestEvaluationProof
  (vectorOne vectorTwo exactEqualityEvaluation exactPredecessorEvaluation)
open InternalLessThan (ltTest)
open InternalLessThanEvaluationProof (exactLessThanEvaluation)
open NumberedMultisetNumeric (numbersNumber)
open NumberedMultisetNumericSupportProof (numbersRoundTrip)
open NumberedWindowAnnotationAlgorithm (declaration)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowAtomicRawStepFieldProof (codeOfNode nodePacked)
open NumberedWindowCopyAlgorithm (Entries copy copyRows allowedTarget compareRanks)
open NumberedWindowFieldAlgorithm (pack packNode unpackNode)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeDispatchProgramControlProof (literalEvaluation)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalLiteralRootDispatchNumericProof (guard exact_LiteralRootGuard)
open NumberedWindowInternalSparsePairEvaluationProof (consValue)
open NumberedWindowInternalSparsePathEnvelope (run field)
open NumberedWindowInternalSparsePathEnvelopeArityEvaluationProof (nodeArity)
open NumberedWindowInternalSparseRawFunctionFrame (onRaw frameSlot)
open NumberedWindowInternalSparseRawFunctionFrameNumericASTProof (tape atSlot)
open NumberedWindowInternalSparseScratchMembership (scratchMember)
open NumberedWindowInternalSparseScratchMembershipNumericChecks (exact_AllInputScratchMembership)
open NumberedWindowInternalSparseTypedRawTargets (ActualRawSyntax)
open NumberedWindowMarkRootAlgorithm (guarded)
open NumberedWindowOwnerAlgorithm (owner copies)
open NumberedWindowPairAlgorithm (pair)
open NumberedWindowRootDispatchAlgorithm (parts)
open NumberedWindowSyntaxAlgorithm (syntaxBits termNext termParts)
open Paper16AccessibilityMilestoneConstructorCoordinatesPackedProofV1 (fieldPacked)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (emitNumbered rootExpected positiveLabel)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkTargetsV1 (numberedSource)
open Paper16AccessibilityMilestoneSharedExchangeTransparentCopyGuardTargetsV1
open Paper16AccessibilityMilestoneSharedExchangeTransparentCopyTargetsV1
open Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3 (literalMember)
open Paper16AccessibilityMilestoneWrappedJoinedCopyRankMaskTargetsV1 (copyRankSourceMember)

private theorem unaryValue {n : Nat} (P : Program 1) (A : Program n) (xs : List.Vector Nat n) :
    evaluate (.composition P ![A]) xs = run P (evaluate A xs) := by
  rw [evaluate,vectorOne] <;> rfl

private theorem binaryValue {n : Nat} (P : Program 2) (A B : Program n) (xs : List.Vector Nat n) :
    evaluate (.composition P ![A,B]) xs = evaluate P (evaluate A xs ::ᵥ evaluate B xs ::ᵥ nil) := by
  rw [evaluate,vectorTwo] <;> rfl

private theorem bitAnd (P Q : Program 3) (xs : List.Vector Nat 3) :
    evaluate (conjunction P Q) xs = 1 ↔ evaluate P xs = 1 ∧ evaluate Q xs = 1 := by
  rw [actualConjunctionEvaluation]
  split <;> simp_all

private theorem equalBit (P Q : Program 3) (xs : List.Vector Nat 3) :
    evaluate (.composition equalityTest ![P,Q]) xs = 1 ↔ evaluate P xs = evaluate Q xs := by
  rw [binaryValue,exactEqualityEvaluation]
  split <;> simp_all

private theorem consNumeric (P Q : Program 3) (xs : List.Vector Nat 3) :
    evaluate (consOf P Q) xs = pair (evaluate P xs) (evaluate Q xs) + 1 := by
  unfold consOf
  rw [evaluate,vectorTwo]
  exact consValue _ _

private theorem onRawValue (P : Program 1) (side : Fin 3) (q w r : Nat) :
    evaluate (onRaw P side) (tape q w r) = run P ((tape q w r).get side) := by
  change evaluate (.composition P ![.projection side]) (tape q w r) = _
  rw [unaryValue]
  rfl

private theorem literalMemberValue (codes : List Nat) (key : Nat) :
    run (literalMember codes) key = (decide (key ∈ codes)).toNat := by
  have encoded (xs : List Nat) : Encodable.encode xs = numbersNumber xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [Encodable.encode_list_cons,Encodable.encode_nat,ih,numbersNumber,Nat.add_comm 1] <;> rfl
  unfold run literalMember
  rw [evaluate,vectorTwo]
  change evaluate scratchMember
    (evaluate (literal 1 (Encodable.encode codes)) (key ::ᵥ nil) ::ᵥ key ::ᵥ nil) = _
  rw [literalEvaluation,exact_AllInputScratchMembership,encoded,numbersRoundTrip]
  change (codes.any (fun x => x == key)).toNat = _
  have same : codes.any (fun x => x == key) = decide (key ∈ codes) := by
    by_cases yes : key ∈ codes
    · rw [decide_eq_true yes]
      exact List.any_eq_true.mpr ⟨key,yes,by simp⟩
    · rw [decide_eq_false yes]
      cases observed : codes.any (fun x => x == key)
      · rfl
      · obtain ⟨x,hx,e⟩ := List.any_eq_true.mp observed
        exact (yes ((beq_iff_eq.mp e) ▸ hx)).elim
  rw [same]

private theorem sourceMember (S : Spine.Signature) (K : List Ty) (q w r : Nat) :
    evaluate (copyRankSourceMember S K) (tape q w r) =
      (decide (run (field 0) q ∈ (fixed S K).window.2)).toNat := by
  rw [copyRankSourceMember,unaryValue,frameSlot,onRawValue,literalMemberValue]
  rfl

private theorem pairs (S : Spine.Signature) (K : List Ty) (f g : Nat) :
    (f,g) ∈ copyReplayPairs S K ↔ f ∈ (fixed S K).window.2 ∧ g ∈ (fixed S K).window.2 ∧
      compareRanks true S.entries f g = true := by
  unfold copyReplayPairs
  constructor
  · intro held
    obtain ⟨picked,rank⟩ := List.mem_filter.mp held
    obtain ⟨f',first,mapped⟩ := List.mem_flatMap.mp picked
    obtain ⟨g',second,eq⟩ := List.mem_map.mp mapped
    have hf : f' = f := congrArg Prod.fst eq
    have hg : g' = g := congrArg Prod.snd eq
    exact ⟨hf ▸ first,hg ▸ second,rank⟩
  · rintro ⟨left,right,rank⟩
    exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨f,left,List.mem_map.mpr ⟨g,right,rfl⟩⟩,rank⟩

private theorem numberedSourceShape (q w r : Nat) :
    evaluate numberedSource (tape q w r) = 1 ↔ ∃ fs, unpackNode q = some (5,fs) ∧ fs.length = 5 := by
  rw [numberedSource,onRawValue]
  change run (header 5 5) q = 1 ↔ _
  exact nodeArity (literal 1 5) 5 q 5 (literalEvaluation 1 5 (q ::ᵥ nil))

private theorem sourceField (f t k bs es w r : Nat) (i : Nat) :
    evaluate (frameSlot i 0) (tape (packNode 5 [f,t,k,bs,es]) w r) =
      ([f,t,k,bs,es].drop i).headD 0 := by
  rw [frameSlot,onRawValue]
  exact fieldPacked 5 [f,t,k,bs,es] i

private theorem emittedOwner (domain f t k bs es w r : Nat) :
    evaluate (copyOwnerAt domain) (tape (packNode 5 [f,t,k,bs,es]) w r) = owner f k.pred bs es domain := by
  let xs := tape (packNode 5 [f,t,k,bs,es]) w r
  have head : evaluate (frameSlot 0 0) xs = f := sourceField f t k bs es w r 0
  have stamp : evaluate (frameSlot 2 0) xs = k := sourceField f t k bs es w r 2
  have base : evaluate (frameSlot 3 0) xs = bs := sourceField f t k bs es w r 3
  have extra : evaluate (frameSlot 4 0) xs = es := sourceField f t k bs es w r 4
  have smaller : evaluate (.composition predecessor ![frameSlot 2 0]) xs = k.pred := by
    rw [unaryValue,stamp]
    exact exactPredecessorEvaluation k
  change evaluate (copyOwnerAt domain) xs = _
  simp only [copyOwnerAt,emitNumbered,consNumeric,literalEvaluation,head,base,extra,smaller,
    owner,packNode,pack] <;> rfl

private theorem emittedList (ds : List Nat) (f t k bs es w r : Nat) :
    evaluate (copyOwnerList ds) (tape (packNode 5 [f,t,k,bs,es]) w r) = copies f k.pred bs es ds := by
  induction ds with
  | nil => rfl
  | cons domain tail ih =>
    rw [copyOwnerList,consNumeric,emittedOwner,ih] <;> rfl

private theorem emittedTarget (g f t k bs es w r : Nat) :
    evaluate (copyExpected g) (tape (packNode 5 [f,t,k,bs,es]) w r) =
      packNode 4 [g,copies f k.pred bs es (declaration g).2] := by
  simp only [copyExpected,consNumeric,literalEvaluation]
  rw [emittedList]
  rfl

private theorem rowAccept (f g h t k bs es w r : Nat) :
    evaluate (copyReplayRow f g) (tape (packNode 5 [h,t,k,bs,es]) w r) = 1 ↔
      h = f ∧ t = (declaration g).1 ∧ r = packNode 4 [g,copies h k.pred bs es (declaration g).2] := by
  let xs := tape (packNode 5 [h,t,k,bs,es]) w r
  have head : evaluate (frameSlot 0 0) xs = h := sourceField h t k bs es w r 0
  have ann : evaluate (frameSlot 1 0) xs = t := sourceField h t k bs es w r 1
  have result : evaluate (.projection (2 : Fin 3)) xs = r := rfl
  change evaluate (copyReplayRow f g) xs = 1 ↔ _
  simp only [copyReplayRow,bitAnd,equalBit,head,ann,rootExpected,result,literalEvaluation]
  rw [emittedTarget]
  exact and_congr_right fun _ => and_congr_right fun _ => eq_comm

private theorem choices (rows : List (Nat × Nat)) (xs : List.Vector Nat 3) :
    evaluate (copyReplayRows rows) xs = 1 ↔
      ∃ p ∈ rows, evaluate (copyReplayRow p.1 p.2) xs = 1 := by
  induction rows with
  | nil =>
    change (0 : Nat) = 1 ↔ _
    simp
  | cons p rest ih =>
    obtain ⟨f,g⟩ := p
    rw [copyReplayRows,evalBranch,GorbowVerifierNormalization.Proof.actualEvaluation.2]
    by_cases accepted : evaluate (copyReplayRow f g) xs = 1
    · rw [if_pos accepted,if_neg Nat.one_ne_zero,literalEvaluation]
      exact ⟨fun _ => ⟨(f,g),List.mem_cons_self,accepted⟩,fun _ => rfl⟩
    · rw [if_neg accepted,if_pos rfl,ih]
      constructor
      · rintro ⟨p,mem,h⟩
        exact ⟨p,List.mem_cons_of_mem _ mem,h⟩
      · rintro ⟨p,mem,h⟩
        rcases List.mem_cons.mp mem with rfl | later
        · exact (accepted h).elim
        · exact ⟨p,later,h⟩

private theorem positiveStamp (f t k bs es w r : Nat) :
    evaluate positiveLabel (tape (packNode 5 [f,t,k,bs,es]) w r) = 1 ↔ k ≠ 0 := by
  let xs := tape (packNode 5 [f,t,k,bs,es]) w r
  have stamp : evaluate (frameSlot 2 0) xs = k := sourceField f t k bs es w r 2
  have empty : evaluate (constantZero 3) xs = 0 := rfl
  change evaluate positiveLabel xs = 1 ↔ _
  rw [positiveLabel,binaryValue,empty,stamp,exactLessThanEvaluation]
  by_cases h : k = 0 <;> simp [h,Nat.pos_of_ne_zero]

private theorem arityNumbered (q : Nat) (fs : List Nat)
    (view : unpackNode q = some (5,fs)) (valid : (syntaxBits q).1 = true) :
    ∃ f t k bs es, fs = [f,t,k,bs,es] := by
  simp only [syntaxBits,termNext,view,Option.any] at valid
  rcases fs with _ | ⟨f,_ | ⟨t,_ | ⟨k,_ | ⟨bs,_ | ⟨es,_ | ⟨x,rest⟩⟩⟩⟩⟩⟩ <;> simp [termParts] at valid
  exact ⟨f,t,k,bs,es,rfl⟩

private theorem arityOrdinary (q : Nat) (fs : List Nat)
    (view : unpackNode q = some (4,fs)) (valid : (syntaxBits q).1 = true) :
    ∃ f bs, fs = [f,bs] := by
  simp only [syntaxBits,termNext,view,Option.any] at valid
  rcases fs with _ | ⟨f,_ | ⟨bs,_ | ⟨x,rest⟩⟩⟩ <;> simp [termParts] at valid
  exact ⟨f,bs,rfl⟩

private theorem validReports (V : Program 1) (fit : ActualRawSyntax V) (q w r : Nat) :
    (evaluate (onRaw V 0) (tape q w r) = 1 ↔ (syntaxBits q).1 = true) ∧
    (evaluate (onRaw V 2) (tape q w r) = 1 ↔ (syntaxBits r).1 = true) := by
  rw [onRawValue,onRawValue]
  change (run V q = 1 ↔ _) ∧ (run V r = 1 ↔ _)
  change (evaluate V (q ::ᵥ nil) = 1 ↔ _) ∧ (evaluate V (r ::ᵥ nil) = 1 ↔ _)
  rw [fit q,fit r]
  cases (syntaxBits q).1 <;> cases (syntaxBits r).1 <;> decide

private theorem checkedCopy (S : Spine.Signature) (K : List Ty) (V : Program 1)
    (fit : ActualRawSyntax V) (q cert r : Nat)
    (sourceListed : run (field 0) q ∈ (fixed S K).window.2) :
    evaluate (transparentCopyCheck S K V) (tape q cert r) = 1 ↔
      copy S.entries (fixed S K).window.2 q r = true := by
  let heads := (fixed S K).window.2
  let xs := tape q cert r
  have reports := validReports V fit q cert r
  rw [transparentCopyCheck,bitAnd,bitAnd,bitAnd,bitAnd]
  rw [reports.1,reports.2,numberedSourceShape q cert r,choices]
  constructor
  · rintro ⟨src,dst,⟨fs,view,size⟩,positive,⟨gPair,listed,row⟩⟩
    obtain ⟨f,t,k,bs,es,rfl⟩ := arityNumbered q fs view src
    obtain ⟨u,g⟩ := gPair
    have source := codeOfNode view
    have atStamp : k ≠ 0 :=
      (positiveStamp f t k bs es cert r).mp (by simpa only [source] using positive)
    obtain ⟨sameHead,sameType,sameTarget⟩ :=
      (rowAccept u g f t k bs es cert r).mp (by simpa only [source] using row)
    have legal := (pairs S K u g).mp listed
    rw [sameHead] at view
    rw [copy,guarded,src,dst,view,sameTarget,nodePacked]
    simp [Option.any,copyRows,allowedTarget,atStamp,sameType,sameHead,legal.2.2,legal.2.1]
  · intro held
    unfold copy guarded at held
    simp only [Bool.and_eq_true,and_assoc] at held
    obtain ⟨src,dst,rest⟩ := held
    cases qView : unpackNode q with
    | none => simp [qView] at rest
    | some lhs =>
      obtain ⟨qTag,qFields⟩ := lhs
      cases rView : unpackNode r with
      | none => simp [qView,rView] at rest
      | some rhs =>
        obtain ⟨rTag,rFields⟩ := rhs
        simp only [qView,rView,Option.any,copyRows,allowedTarget,Bool.and_eq_true,and_assoc,
          beq_iff_eq,bne_iff_ne,Prod.fst,Prod.snd] at rest
        obtain ⟨rfl,rfl,positive,typed,ranking,member,owned⟩ := rest
        obtain ⟨f,t,k,bs,es,rfl⟩ := arityNumbered q qFields qView src
        obtain ⟨g,args,rfl⟩ := arityOrdinary r rFields rView dst
        have lhs := codeOfNode qView
        have rhs := codeOfNode rView
        have initial : f ∈ heads := by simpa [heads,lhs,fieldPacked] using sourceListed
        have selected : (f,g) ∈ copyReplayPairs S K :=
          (pairs S K f g).mpr ⟨initial,List.contains_iff_mem.mp member,ranking⟩
        have ownerEq : copies f k.pred bs es (declaration g).2 = args := owned
        have check : evaluate (copyReplayRow f g) (tape q cert r) = 1 := by
          rw [lhs]
          exact (rowAccept f g f t k bs es cert r).mpr ⟨rfl,typed,by rw [rhs,ownerEq]⟩
        exact ⟨src,dst,⟨[f,t,k,bs,es],rfl,rfl⟩,
          by rw [lhs]; exact (positiveStamp f t k bs es cert r).mpr positive,
          ⟨(f,g),selected,check⟩⟩

set_option maxHeartbeats 600000 in
theorem exact_GuardedTransparentCopyLeafFit : GuardedTransparentCopyLeafFit := by
  intro S K V old rules fitV oldFit tag q cert r fs shape
  by_cases copyTag : tag = 3
  · subst tag
    let xs := tape q cert r
    change evaluate (guardedTransparentCopyLeaf S K V old 3) xs = _
    rw [guardedTransparentCopyLeaf,if_pos rfl,evalBranch,sourceMember]
    by_cases source : run (field 0) q ∈ (fixed S K).window.2
    · rw [decide_eq_true source]
      change evaluate (conjunction (guard 3 0) (transparentCopyCheck S K V)) xs = _
      rw [actualConjunctionEvaluation]
      cases fs with
      | nil =>
        have okay : evaluate (guard 3 0) xs = 1 :=
          (exact_LiteralRootGuard 3 0 q cert r).mpr ⟨[],shape,rfl⟩
        simp only [okay,eq_self,true_and]
        have checked : evaluate (transparentCopyCheck S K V) xs = 1 ↔
            copy S.entries (fixed S K).window.2 q r = true :=
          checkedCopy S K V fitV q cert r source
        change (if evaluate (transparentCopyCheck S K V) xs = 1 then 1 else 0) =
          (copy S.entries (fixed S K).window.2 q r).toNat
        by_cases hit : copy S.entries (fixed S K).window.2 q r = true
        · rw [if_pos (checked.mpr hit),hit] <;> rfl
        · have rejected : evaluate (transparentCopyCheck S K V) xs ≠ 1 :=
            fun assumed => hit (checked.mp assumed)
          have empty : copy S.entries (fixed S K).window.2 q r = false := by
            cases result : copy S.entries (fixed S K).window.2 q r
            · rfl
            · exact (hit result).elim
          rw [if_neg rejected,empty] <;> rfl
      | cons field tail =>
        have malformed : evaluate (guard 3 0) xs ≠ 1 := by
          intro accepted
          obtain ⟨other,actual,arity⟩ := (exact_LiteralRootGuard 3 0 q cert r).mp accepted
          rw [shape] at actual
          have eq : field :: tail = other := (Prod.mk.inj (Option.some.inj actual)).2
          rw [← eq] at arity
          simp at arity
        rw [if_neg (fun h => malformed h.1)] <;> rfl
    · rw [decide_eq_false source]
      exact oldFit 3 q cert r fs shape
  · rw [guardedTransparentCopyLeaf,if_neg copyTag]
    exact oldFit tag q cert r fs shape

#print axioms exact_GuardedTransparentCopyLeafFit

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentCopyNumericProofV1
