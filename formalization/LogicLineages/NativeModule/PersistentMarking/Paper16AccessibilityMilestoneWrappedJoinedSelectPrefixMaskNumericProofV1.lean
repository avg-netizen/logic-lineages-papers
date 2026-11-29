module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectPrefixMaskTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectPrefixTermsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsSelectTapeProofV3
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesPackedProofV1
import LogicLineages.PersistentMarking.NumberedWindowAtomicRawStepFieldProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchProgramControlProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFunctionalRawUnionNumericProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeCellEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameNumericASTProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipNumericChecks
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceCalibrationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationStepPeelEvaluationSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestEvaluationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanEvaluationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionEvaluationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.NumberedMultisetNumericSupportProof

/-! Frozen target SHA-256 e2316a0591183867a4fcdd217dde3787fca7cd498a957d3b3c97e0aaa1603495. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectPrefixMaskNumericProofV1

open LogicLineages.ComputabilityKnowledge GorbowPRProgram List.Vector
open LogicLineages.ComputabilityKnowledge.GorbowVerifierNormalization (normalize)
open LogicLineages.OrdinalComparison.TerminationOrdering ID1Completion
open InternalAcceptance (constantZero)
open InternalAcceptanceCalibrationProof (evalBranch evalNormalize)
open InternalApplicationStepPeelEvaluationSupportProof (conjunctionEvaluation)
open InternalEqualityTest (equalityTest)
open InternalEqualityTestEvaluationProof (vectorOne vectorTwo exactEqualityEvaluation)
open InternalLessThan (constantOne)
open InternalLessThanSupportProof (oneConstantValue)
open InternalRawListRecursion (lookup)
open InternalRawListRecursionEvaluationProof (lookupConsZero lookupConsSuccessor)
open NumberedMultisetNumeric (numbersNumber)
open NumberedMultisetNumericSupportProof (numbersRoundTrip)
open NumberedWindowAddressAlgorithm (contextView)
open NumberedWindowAnnotationAlgorithm (annotations)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowAtomicRawStepFieldProof (codeOfNode)
open NumberedWindowFieldAlgorithm (unpack unpackNode pack packNode)
open NumberedWindowInternalDirectTypedListTargets (parsedPayload)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeDispatchProgramControlProof (literalEvaluation)
open NumberedWindowInternalFunctionalRawUnionNumericProof (exact_ParsedPayloadOnList)
open NumberedWindowInternalSparsePathEnvelope (run)
open NumberedWindowInternalSparsePathEnvelopeCellEvaluationProof (packOfUnpack)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot)
open NumberedWindowInternalSparseRawFunctionFrameNumericASTProof (tape atSlot)
open NumberedWindowInternalSparseScratchMembership (scratchMember)
open NumberedWindowInternalSparseScratchMembershipNumericChecks (exact_AllInputScratchMembership)
open NumberedWindowMarkRootAlgorithm (guarded)
open NumberedWindowOwnerAlgorithm (plan applyCopies)
open NumberedWindowRootDispatchAlgorithm (fixed parts flagView)
open NumberedWindowSelectAlgorithm (select chosen fromOwner body)
open NumberedWindowSyntaxAlgorithm (syntaxBits termNext termParts)
open Paper16AccessibilityMilestoneConstructorCoordinatesPackedProofV1 (fieldPacked)
open Paper16AccessibilityMilestoneConstructorRuleRowsSelectTapeProofV3 (exact_SelectRouteCoverage)
open Paper16AccessibilityMilestoneConstructorRuleRowsSelectTapeTargetsV3 (selectRoutes)
open Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3 (literalMember)
open Paper16AccessibilityMilestoneWrappedJoinedSelectLookupTargetsV1
open Paper16AccessibilityMilestoneWrappedJoinedSelectPrefixMaskTargetsV2
open Paper16AccessibilityMilestoneWrappedJoinedSelectPrefixTermsProofV1
  (exact_SelectPlanPrefixInversion exact_RawSelectPrefixValues)
open Paper16AccessibilityMilestoneWrappedJoinedSelectPrefixTermsTargetsV1 (rawSelectApplyPrefix)
open Spine (ArrowPrefix)

private theorem unaryEval {n : Nat} (p : Program 1) (a : Program n) (v : List.Vector Nat n) :
    evaluate (.composition p ![a]) v = evaluate p (evaluate a v ::ᵥ nil) := by
  rw [evaluate,vectorOne] <;> rfl

private theorem binaryEval {n : Nat} (p : Program 2) (a b : Program n) (v : List.Vector Nat n) :
    evaluate (.composition p ![a,b]) v = evaluate p (evaluate a v ::ᵥ evaluate b v ::ᵥ nil) := by
  rw [evaluate,vectorTwo] <;> rfl

private theorem originalLookup (i : Nat) (xs : List Nat) (q : Nat) (inSlot : xs[i]? = some q) :
    evaluate lookup (i ::ᵥ numbersNumber xs ::ᵥ nil) = q := by
  induction i generalizing xs with
  | zero =>
    cases xs with
    | nil => simp at inSlot
    | cons a tail =>
      change some a = some q at inSlot
      cases inSlot
      exact lookupConsZero _ _
  | succ i ih =>
    cases xs with
    | nil => simp at inSlot
    | cons a tail =>
      change tail[i]? = some q at inSlot
      change evaluate lookup ((i+1) ::ᵥ (1 + Nat.pair a (numbersNumber tail)) ::ᵥ nil) = q
      rw [lookupConsSuccessor]
      exact ih tail inSlot

private theorem readFlag (flag : Nat) (extra : Bool) (h : flagView flag = some extra) :
    flag = if extra then 1 else 0 := by
  cases flag with
  | zero => simpa [flagView] using congrArg (fun x => if x then (1 : Nat) else 0) (Option.some.inj h)
  | succ k =>
    cases k with
    | zero => simpa [flagView] using congrArg (fun x => if x then (1 : Nat) else 0) (Option.some.inj h)
    | succ k => simp [flagView] at h

private theorem originalRoute (extra : Bool) (i : Nat) (domains : List Nat) (q r : Nat)
    (held : select extra i domains q r = true) :
    ∃ f ann k bs es picked xs, q = packNode 5 [f,ann,k+1,bs,es] ∧
      unpack (if extra then es else bs) = some xs ∧ xs[i]? = some picked ∧
      (annotations picked).1 = (plan ann domains).1 ∧
      applyCopies f k bs es picked (plan ann domains).2 = r := by
  unfold select guarded at held
  simp only [Bool.and_eq_true,and_assoc] at held
  obtain ⟨qTyped,_,moved⟩ := held
  cases view : unpackNode q with
  | none => simp [view] at moved
  | some a =>
    obtain ⟨tag,fields⟩ := a
    simp only [view,Option.any,body,fromOwner,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,and_assoc] at moved
    obtain ⟨rfl,active,picked⟩ := moved
    simp only [syntaxBits,termNext,view,Option.any] at qTyped
    rcases fields with _ | ⟨f,_ | ⟨ann,_ | ⟨label,_ | ⟨bs,_ | ⟨es,_ | ⟨excess,rest⟩⟩⟩⟩⟩⟩ <;>
      simp [termParts] at qTyped
    cases label with
    | zero => exact (active rfl).elim
    | succ k =>
      cases take : chosen extra i bs es with
      | none => simp [take] at picked
      | some a =>
        have evaluated : (annotations a).1 = (plan ann domains).1 ∧
            applyCopies f k bs es a (plan ann domains).2 = r := by
          have selected : (chosen extra i bs es).any (fun arg =>
              ((annotations arg).1 == (plan ann domains).1) &&
                (applyCopies f k bs es arg (plan ann domains).2 == r)) = true := picked
          simpa only [take,Option.any_some,Bool.and_eq_true,beq_iff_eq] using selected
        unfold chosen at take
        cases args : unpack (if extra then es else bs) with
        | none => simp [args] at take
        | some xs =>
          have ix : xs[i]? = some a := by simpa [args] using take
          exact ⟨f,ann,k,bs,es,a,xs,codeOfNode view,args,ix,evaluated.1,evaluated.2⟩

private theorem membership (codes : List Nat) (key : Nat) :
    run (literalMember codes) key = (decide (key ∈ codes)).toNat := by
  have coded (xs : List Nat) : Encodable.encode xs = numbersNumber xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [Encodable.encode_list_cons,Encodable.encode_nat,ih,numbersNumber,Nat.add_comm 1] <;> rfl
  unfold run literalMember
  rw [evaluate,vectorTwo]
  change evaluate scratchMember
    (evaluate (literal 1 (Encodable.encode codes)) (key ::ᵥ nil) ::ᵥ key ::ᵥ nil) = _
  rw [literalEvaluation,exact_AllInputScratchMembership,coded,numbersRoundTrip]
  change (codes.any (fun x => x == key)).toNat = _
  have known : codes.any (fun x => x == key) = decide (key ∈ codes) := by
    by_cases yes : key ∈ codes
    · rw [decide_eq_true yes]
      exact List.any_eq_true.mpr ⟨key,yes,by simp⟩
    · rw [decide_eq_false yes]
      cases seen : codes.any (fun x => x == key)
      · rfl
      · obtain ⟨x,h,e⟩ := List.any_eq_true.mp seen
        exact (yes ((beq_iff_eq.mp e) ▸ h)).elim
  rw [known]

private theorem rawDomainValue (ds : Nat) (domains : List Nat)
    (view : contextView ds = some domains) : ds = pack domains := by
  unfold contextView at view
  cases parsed : unpack ds with
  | none => simp [parsed] at view
  | some xs =>
    have returnAt : (if xs.all NumberedWindowAddressAlgorithm.typeBit then some xs else none) = some domains := by
      rw [parsed] at view
      exact view
    split at returnAt
    · exact packOfUnpack ds (by simpa only [Option.some.inj returnAt] using parsed)
    · cases returnAt

private theorem acceptsRoute (Ann : Program 1) (routes : List (List Ty × Ty))
    (domains : List Ty) (τ : Ty) (xs : List.Vector Nat 3)
    (listed : (domains,τ) ∈ routes) (one : evaluate (rawSelectPrefixTest Ann domains τ) xs = 1) :
    evaluate (rawSelectPrefixBranches Ann routes) xs = 1 := by
  induction routes with
  | nil => cases listed
  | cons entry tail ih =>
    obtain ⟨ds,ty⟩ := entry
    rw [rawSelectPrefixBranches,evalBranch,evalNormalize]
    have emit : evaluate (constantOne 3) xs = 1 := rfl
    rcases List.mem_cons.mp listed with eq | member
    · cases eq
      simp [one,emit]
    · by_cases h : evaluate (rawSelectPrefixTest Ann ds ty) xs = 1
      · simp [h,emit]
      · simp [h,ih member]

set_option maxHeartbeats 900000 in
theorem exact_RawSelectPrefixMaskNumeric : RawSelectPrefixMaskNumeric := by
  intro Ann K entries heads q payload r fields annFit payloadView held
  rcases fields with _ | ⟨flag,_ | ⟨i,_ | ⟨binder,_ | ⟨excess,rest⟩⟩⟩⟩ <;>
    simp only [parts,Bool.false_eq_true] at held
  change ((flagView flag).any (fun e => (contextView binder).any (fun d => select e i d q r))) = true at held
  cases flagAt : flagView flag with
  | none => simp [flagAt] at held
  | some extra =>
    cases atDomains : contextView binder with
    | none => simp [flagAt,atDomains] at held
    | some rawDomains =>
      have accepted : select extra i rawDomains q r = true := by simpa [flagAt,atDomains] using held
      obtain ⟨f,ann,k,bs,es,chosen,xs,packed,parsed,chosenAt,typeAt,dest⟩ :=
        originalRoute extra i rawDomains q r accepted
      let v := tape q payload r
      have src : v.get 0 = q := rfl
      have cert : v.get 1 = payload := rfl
      have qView (n : Nat) : evaluate (frameSlot n 0) v = ([f,ann,k+1,bs,es].drop n).headD 0 := by
        rw [frameSlot,atSlot,src,packed,fieldPacked]
      have pView (n : Nat) : evaluate (frameSlot n 1) v = ([flag,i,binder].drop n).headD 0 := by
        rw [frameSlot,atSlot,cert,codeOfNode payloadView,fieldPacked]
      have decoded : evaluate rawSelectDecoded v = numbersNumber xs := by
        rw [rawSelectDecoded,evalBranch,pView 0]
        change (if flag = 0 then evaluate (rawSelectDecodeSide 3) v else evaluate (rawSelectDecodeSide 4) v) = _
        rw [readFlag flag extra flagAt]
        cases extra with
        | false =>
          change evaluate (rawSelectDecodeSide 3) v = _
          rw [rawSelectDecodeSide,unaryEval,qView 3]
          exact exact_ParsedPayloadOnList bs xs parsed
        | true =>
          change evaluate (rawSelectDecodeSide 4) v = _
          rw [rawSelectDecodeSide,unaryEval,qView 4]
          exact exact_ParsedPayloadOnList es xs parsed
      have seed : evaluate rawSelectSeed v = chosen := by
        rw [rawSelectSeed,binaryEval,pView 1,decoded]
        exact originalLookup i xs chosen chosenAt
      have ty : evaluate (rawSelectType Ann) v = (annotations chosen).1 := by
        rw [rawSelectType,unaryEval,seed,annFit]
      have member : evaluate (rawSelectTypeMember Ann K) v =
          (decide ((annotations chosen).1 ∈ K.map encodeTy)).toNat := by
        rw [rawSelectTypeMember,unaryEval,ty]
        exact membership (K.map encodeTy) (annotations chosen).1
      change evaluate (rawSelectPrefixMask Ann K) v = 1
      rw [rawSelectPrefixMask,evalBranch,member]
      by_cases listed : (annotations chosen).1 ∈ K.map encodeTy
      · rw [decide_eq_true listed]
        change evaluate (rawSelectPrefixBranches Ann (selectRoutes K)) v = 1
        obtain ⟨σ,inK,code⟩ := List.mem_map.mp listed
        obtain ⟨domains,τ,ds,res,own⟩ := exact_SelectPlanPrefixInversion rawDomains ann σ (typeAt.symm.trans code.symm)
        have onRoute : (domains,τ) ∈ selectRoutes K := exact_SelectRouteCoverage K domains τ (own ▸ inK)
        apply acceptsRoute Ann (selectRoutes K) domains τ v onRoute
        have physical : evaluate (rawSelectApplyPrefix τ rawSelectSeed domains) v = r := by
          have actualSeed : evaluate rawSelectSeed (packNode 5 [f,ann,k+1,bs,es] ::ᵥ payload ::ᵥ r ::ᵥ nil) = chosen := by
            simpa only [v,tape,packed] using seed
          have built := exact_RawSelectPrefixValues domains τ rawSelectSeed f ann k bs es chosen payload r actualSeed
          have final := built.trans (by simpa only [← ds,← res] using dest)
          simpa only [v,tape,packed] using final
        have typedPicked : evaluate (rawSelectType Ann) v = encodeTy (ArrowPrefix domains τ) :=
          ty.trans (code.symm.trans (congrArg encodeTy own))
        have rawBinders : binder = pack (domains.map encodeTy) := (rawDomainValue binder rawDomains atDomains).trans (congrArg pack ds)
        have ownerTy : evaluate (frameSlot 1 0) v = encodeTy τ := (qView 1).trans res
        have witness : evaluate (frameSlot 2 1) v = pack (domains.map encodeTy) := (pView 2).trans rawBinders
        have self (a : Nat) : evaluate equalityTest (a ::ᵥ a ::ᵥ nil) = 1 :=
          (exactEqualityEvaluation a a).trans (if_pos rfl)
        have out : evaluate (.projection (2 : Fin 3)) v = r := rfl
        simp only [rawSelectPrefixTest,conjunctionEvaluation,binaryEval,literalEvaluation,typedPicked,
          ownerTy,witness,physical,out,self,eq_self,and_self,ite_true]
      · rw [decide_eq_false listed]
        rfl

#print axioms exact_RawSelectPrefixMaskNumeric

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectPrefixMaskNumericProofV1
