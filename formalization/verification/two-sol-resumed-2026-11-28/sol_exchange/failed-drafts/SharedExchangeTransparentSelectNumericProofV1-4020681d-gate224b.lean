module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentSelectTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectLookupNumericProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectPrefixMaskNumericProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectPrefixTermsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesPackedProofV1
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticAddressAlgorithmChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticOwnerChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticTyCodeProof
import LogicLineages.PersistentMarking.NumberedWindowAtomicRawStepFieldProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverHeaderFieldsNumericProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchProgramControlProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFunctionalRawUnionNumericProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserNumericChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameNumericASTProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceCalibrationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationStepPeelEvaluationSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestEvaluationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanEvaluationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionEvaluationProof

/-! Frozen target SHA-256 `2621f869dccff218ea705c57bfef865c008554969d6da82a9b925a229e95fe20`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentSelectNumericProofV1

open LogicLineages.ComputabilityKnowledge GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering ID1Completion
open InternalAcceptance (branch conjunction constantZero)
open InternalAcceptanceCalibrationProof (evalBranch evalNormalize)
open InternalApplicationStepPeelEvaluationSupportProof (conjunctionEvaluation)
open InternalEqualityTest (equalityTest)
open InternalEqualityTestEvaluationProof (vectorOne vectorTwo exactEqualityEvaluation)
open InternalLessThan (ltTest constantOne)
open InternalLessThanEvaluationProof (exactLessThanEvaluation)
open InternalRawListRecursion (lookup drop)
open InternalRawListRecursionEvaluationProof (dropZero dropCons dropSuccessor lookupConsZero lookupConsSuccessor lookupEvaluation)
open NumberedMultisetNumeric (numbersNumber)
open NumberedWindowAddressAlgorithm (contextView typeBit)
open NumberedWindowAnnotationAlgorithm (annotations)
open NumberedWindowArithmeticAddressAlgorithmChecks (exact_ExactTypeGuard)
open NumberedWindowArithmeticOwnerChecks (exact_ExactArrowPrefix)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowArithmeticTyCodeProof (roundtrip)
open NumberedWindowAtomicRawStepFieldProof (codeOfNode unpackPacked)
open NumberedWindowFieldAlgorithm (packNode pack unpack unpackNode)
open NumberedWindowInternalCoverHeaderFieldsNumericProof (exact_CoverHeaderUnpackNode)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeDispatchProgramControlProof (literalEvaluation)
open NumberedWindowInternalFunctionalRawUnionNumericProof (exact_ParsedPayloadOnList)
open NumberedWindowInternalLiteralRootDispatchNumericProof (LeafFit guard exact_LiteralRootGuard)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalSparseFieldParserNumericChecks (exact_ActualEncodedOutput)
open NumberedWindowInternalSparseFieldParserTargets (encodeResult)
open NumberedWindowInternalSparsePathEnvelope (run nodeGood)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot onRaw)
open NumberedWindowInternalSparseRawFunctionFrameNumericASTProof (tape atSlot)
open NumberedWindowInternalSparseTypedRawTargets (ActualRawSyntax)
open NumberedWindowMarkRootAlgorithm (guarded)
open NumberedWindowOwnerAlgorithm (plan applyCopies)
open NumberedWindowRootDispatchAlgorithm (parts flagView)
open NumberedWindowSelectAlgorithm (select chosen fromOwner body)
open NumberedWindowSyntaxAlgorithm (syntaxBits termNext termParts)
open Paper16AccessibilityMilestoneConstructorCoordinatesPackedProofV1 (fieldPacked)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsLiteralTargetsV1 (nonzeroBit)
open Paper16AccessibilityMilestoneConstructorRuleRowsSelectTapeTargetsV3 (selectRoutes)
open Paper16AccessibilityMilestoneSharedExchangeTransparentSelectTargetsV2
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (AnnotationTypeFit)
open Paper16AccessibilityMilestoneWrappedJoinedCopyOwnerGuardTargetsV1 (physicalCopyLabel)
open Paper16AccessibilityMilestoneWrappedJoinedSelectLookupNumericProofV1 (exact_RawSelectLookupCheckNumeric)
open Paper16AccessibilityMilestoneWrappedJoinedSelectLookupTargetsV1
open Paper16AccessibilityMilestoneWrappedJoinedSelectPrefixMaskNumericProofV1 (exact_RawSelectPrefixMaskNumeric)
open Paper16AccessibilityMilestoneWrappedJoinedSelectPrefixMaskTargetsV2
open Paper16AccessibilityMilestoneWrappedJoinedSelectPrefixTermsProofV1 (exact_RawSelectPrefixValues)
open Paper16AccessibilityMilestoneWrappedJoinedSelectPrefixTermsTargetsV1 (rawSelectApplyPrefix)
open Spine (ArrowPrefix)

private theorem oneInput {n : Nat} (P : Program 1) (a : Program n) (v : List.Vector Nat n) :
    evaluate (.composition P ![a]) v = evaluate P (evaluate a v ::ᵥ nil) := by
  rw [evaluate,vectorOne] <;> rfl

private theorem twoInputs {n : Nat} (P : Program 2) (a b : Program n) (v : List.Vector Nat n) :
    evaluate (.composition P ![a,b]) v = evaluate P (evaluate a v ::ᵥ evaluate b v ::ᵥ nil) := by
  rw [evaluate,vectorTwo] <;> rfl

private theorem bitAnd (P Q : Program 3) (xs : List.Vector Nat 3) :
    evaluate (conjunction P Q) xs = 1 ↔ evaluate P xs = 1 ∧ evaluate Q xs = 1 := by
  rw [conjunctionEvaluation]
  split <;> simp_all

private theorem eqBit (P Q : Program 3) (xs : List.Vector Nat 3) :
    evaluate (.composition equalityTest ![P,Q]) xs = 1 ↔ evaluate P xs = evaluate Q xs := by
  rw [twoInputs,exactEqualityEvaluation]
  split <;> simp_all

private theorem nonzero (P : Program 3) (xs : List.Vector Nat 3) :
    evaluate (nonzeroBit P) xs = 1 ↔ evaluate P xs ≠ 0 := by
  rw [nonzeroBit,evalBranch]
  by_cases e : evaluate P xs = 0
  · rw [if_pos e]
    change (0 : Nat) = 1 ↔ _
    simp [e]
  · rw [if_neg e,literalEvaluation]
    simp [e]

private theorem onRawEval (P : Program 1) (j : Fin 3) (xs : List.Vector Nat 3) :
    evaluate (onRaw P j) xs = run P (xs.get j) := by
  change evaluate (.composition P ![.projection j]) xs = _
  rw [oneInput]
  rfl

private theorem numericFlagInv (flag : Nat) :
    flag < 2 → flagView flag = some (flag != 0) := by
  intro bound
  have small : flag = 0 ∨ flag = 1 := by omega
  rcases small with rfl | rfl <;> rfl

private theorem numericFlagRead (flag : Nat) (extra : Bool) (h : flagView flag = some extra) :
    flag < 2 ∧ extra = (flag != 0) := by
  cases flag with
  | zero =>
    have exactFlag : false = extra := Option.some.inj h
    subst extra
    decide
  | succ k =>
    cases k with
    | zero =>
      have exactFlag : true = extra := Option.some.inj h
      subst extra
      decide
    | succ k => simp [flagView] at h

private theorem sourceField (f ann k bs es p dst index : Nat) :
    evaluate (frameSlot index 0) (tape (packNode 5 [f,ann,k+1,bs,es]) p dst) =
      ([f,ann,k+1,bs,es].drop index).headD 0 := by
  rw [frameSlot,atSlot]
  exact fieldPacked _ _ _

private theorem witnessField (q flag index dom dst slot : Nat) :
    evaluate (frameSlot slot 1) (tape q (packNode 2 [flag,index,dom]) dst) =
      ([flag,index,dom].drop slot).headD 0 := by
  rw [frameSlot,atSlot]
  exact fieldPacked _ _ _

private theorem parseValue (f ann k bs es flag index dom dst : Nat) :
    evaluate rawSelectParsed (tape (packNode 5 [f,ann,k+1,bs,es]) (packNode 2 [flag,index,dom]) dst) =
      encodeResult (unpack (if flag = 0 then bs else es)) := by
  rw [rawSelectParsed,evalBranch,witnessField]
  change (if flag = 0 then _ else _) = _
  split <;> rw [oneInput,sourceField] <;> exact exact_ActualEncodedOutput _

private theorem decodedValue (f ann k bs es flag index dom dst : Nat) (ls : List Nat)
    (parsed : unpack (if flag = 0 then bs else es) = some ls) :
    evaluate rawSelectDecoded (tape (packNode 5 [f,ann,k+1,bs,es]) (packNode 2 [flag,index,dom]) dst) =
      numbersNumber ls := by
  rw [rawSelectDecoded,evalBranch,witnessField]
  change (if flag = 0 then _ else _) = _
  by_cases zero : flag = 0
  · rw [if_pos zero,rawSelectDecodeSide,oneInput,sourceField]
    exact exact_ParsedPayloadOnList bs ls (by simpa only [if_pos zero] using parsed)
  · rw [if_neg zero,rawSelectDecodeSide,oneInput,sourceField]
    exact exact_ParsedPayloadOnList es ls (by simpa only [if_neg zero] using parsed)

private theorem numericDrop (index : Nat) (ls : List Nat) :
    evaluate drop (index ::ᵥ numbersNumber ls ::ᵥ nil) = numbersNumber (ls.drop index) := by
  induction index generalizing ls with
  | zero => rw [dropZero,List.drop_zero]
  | succ index ih =>
    cases ls with
    | nil =>
      rw [dropSuccessor]
      have empty := ih []
      change evaluate drop (index ::ᵥ (0 : Nat) ::ᵥ nil) = 0 at empty
      change (Nat.unpair (evaluate drop (index ::ᵥ (0 : Nat) ::ᵥ nil) - 1)).2 = 0
      rw [empty]
      rfl
    | cons h t =>
      change evaluate drop ((index+1) ::ᵥ (1 + Nat.pair h (numbersNumber t)) ::ᵥ nil) =
        numbersNumber (t.drop index)
      rw [dropCons,ih]

private theorem numericLookup (index : Nat) (ls : List Nat) (picked : Nat) (h : ls[index]? = some picked) :
    evaluate lookup (index ::ᵥ numbersNumber ls ::ᵥ nil) = picked := by
  induction index generalizing ls with
  | zero =>
    cases ls with
    | nil => simp at h
    | cons a t =>
      have same : a = picked := Option.some.inj h
      change evaluate lookup (0 ::ᵥ (1 + Nat.pair a (numbersNumber t)) ::ᵥ nil) = picked
      rw [lookupConsZero,same]
  | succ index ih =>
    cases ls with
    | nil => simp at h
    | cons a t =>
      change t[index]? = some picked at h
      change evaluate lookup ((index+1) ::ᵥ (1 + Nat.pair a (numbersNumber t)) ::ᵥ nil) = picked
      rw [lookupConsSuccessor,ih t h]

private theorem dropInside (index : Nat) (ls : List Nat) :
    numbersNumber (ls.drop index) ≠ 0 ↔ ∃ picked, ls[index]? = some picked := by
  constructor
  · intro nonempty
    cases found : ls[index]? with
    | none =>
      have gone : ls.length ≤ index := List.getElem?_eq_none_iff.mp found
      exact False.elim (nonempty (by rw [List.drop_eq_nil_of_le gone]; rfl))
    | some a => exact ⟨a,rfl⟩
  · rintro ⟨a,found⟩
    have bound : index < ls.length := List.getElem?_eq_some_iff.mp found |>.choose
    cases hd : ls.drop index with
    | nil =>
      have zero := congrArg List.length hd
      simp only [List.length_drop,List.length_nil] at zero
      omega
    | cons h t => simp [numbersNumber]

private theorem prefixSome (Ann : Program 1) (routes : List (List Ty × Ty)) (xs : List.Vector Nat 3)
    (positive : evaluate (rawSelectPrefixBranches Ann routes) xs = 1) :
    ∃ domains τ, (domains,τ) ∈ routes ∧ evaluate (rawSelectPrefixTest Ann domains τ) xs = 1 := by
  induction routes with
  | nil => change (0 : Nat) = 1 at positive; omega
  | cons entry rest ih =>
    obtain ⟨domains,τ⟩ := entry
    rw [rawSelectPrefixBranches,evalBranch,evalNormalize] at positive
    by_cases yes : evaluate (rawSelectPrefixTest Ann domains τ) xs = 1
    · exact ⟨domains,τ,List.mem_cons_self,yes⟩
    · have later : evaluate (rawSelectPrefixBranches Ann rest) xs = 1 := by
        simpa only [if_neg yes,if_pos rfl] using positive
      obtain ⟨ds,ty,found,checks⟩ := ih later
      exact ⟨ds,ty,List.mem_cons_of_mem _ found,checks⟩

private theorem packedTypeCodes (domains : List Ty) :
    contextView (pack (domains.map encodeTy)) = some (domains.map encodeTy) := by
  unfold contextView
  rw [unpackPacked]
  have valid : (domains.map encodeTy).all typeBit = true := by
    apply List.all_eq_true.mpr
    intro code mem
    obtain ⟨ty,_,rfl⟩ := List.mem_map.mp mem
    rw [exact_ExactTypeGuard,roundtrip]
    rfl
  change (if (domains.map encodeTy).all typeBit then some (domains.map encodeTy) else none) = _
  rw [if_pos valid]

private theorem acceptedOwner (extra : Bool) (index : Nat) (domains : List Nat) (q r : Nat)
    (hit : select extra index domains q r = true) :
    ∃ f ann k bs es ls picked, q = packNode 5 [f,ann,k+1,bs,es] ∧
      unpack (if extra then es else bs) = some ls ∧ ls[index]? = some picked := by
  unfold select guarded at hit
  simp only [Bool.and_eq_true,and_assoc] at hit
  obtain ⟨qSyntax,_,accepted⟩ := hit
  cases view : unpackNode q with
  | none => simp [view] at accepted
  | some value =>
    obtain ⟨tag,fields⟩ := value
    simp only [view,Option.any,body,fromOwner,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,and_assoc] at accepted
    obtain ⟨rfl,positive,picked⟩ := accepted
    simp only [syntaxBits,termNext,view,Option.any] at qSyntax
    rcases fields with _ | ⟨f,_ | ⟨ann,_ | ⟨label,_ | ⟨bs,_ | ⟨es,_ | ⟨excess,tail⟩⟩⟩⟩⟩⟩ <;>
      simp [termParts] at qSyntax
    cases label with
    | zero => exact (positive rfl).elim
    | succ k =>
      cases take : chosen extra index bs es with
      | none => simp [take] at picked
      | some a =>
        unfold chosen at take
        cases parse : unpack (if extra then es else bs) with
        | none => simp [parse] at take
        | some ls =>
          have inSlot : ls[index]? = some a := by simpa [parse] using take
          exact ⟨f,ann,k,bs,es,ls,a,codeOfNode view,parse,inSlot⟩

private theorem checkedOne (V Ann : Program 1) (K : List Ty) (q p r : Nat) :
    evaluate (transparentSelectCheck V Ann K) (tape q p r) = 1 ↔
      run V q = 1 ∧ run V r = 1 ∧
      evaluate rawSelectLookupCheck (tape q p r) = 1 ∧
      evaluate rawSelectFlag (tape q p r) = 1 ∧
      evaluate rawSelectParsed (tape q p r) ≠ 0 ∧
      evaluate rawSelectDrop (tape q p r) ≠ 0 ∧
      evaluate (rawSelectPrefixBranches Ann (selectRoutes K)) (tape q p r) = 1 := by
  simp only [transparentSelectCheck,bitAnd,onRawEval,nonzero] <;> rfl

private theorem strictFlag (q flag index dom r : Nat) :
    evaluate rawSelectFlag (tape q (packNode 2 [flag,index,dom]) r) = 1 ↔ flag < 2 := by
  rw [rawSelectFlag,twoInputs,witnessField  q flag index dom r 0,literalEvaluation]
  change evaluate ltTest (flag ::ᵥ 2 ::ᵥ nil) = 1 ↔ flag < 2
  rw [exactLessThanEvaluation]
  split <;> simp_all

private theorem freshDrop (f ann k bs es flag index dom r : Nat) (ls : List Nat)
    (parsed : unpack (if flag = 0 then bs else es) = some ls) :
    evaluate rawSelectDrop (tape (packNode 5 [f,ann,k+1,bs,es]) (packNode 2 [flag,index,dom]) r) =
      numbersNumber (ls.drop index) := by
  rw [rawSelectDrop,twoInputs,witnessField,decodedValue _ _ _ _ _ _ _ _ _ ls parsed]
  exact numericDrop index ls

private theorem freshPicked (f ann k bs es flag index dom r : Nat) (ls : List Nat) (picked : Nat)
    (parsed : unpack (if flag = 0 then bs else es) = some ls)
    (indexed : ls[index]? = some picked) :
    evaluate rawSelectSeed (tape (packNode 5 [f,ann,k+1,bs,es]) (packNode 2 [flag,index,dom]) r) = picked := by
  rw [rawSelectSeed,twoInputs,witnessField,decodedValue _ _ _ _ _ _ _ _ _ ls parsed]
  exact numericLookup index ls picked indexed

private theorem fitForward (S : Spine.Signature) (K : List Ty) (V Ann : Program 1)
    (valid : ActualRawSyntax V) (annotation : AnnotationTypeFit Ann)
    (q flag index dom r : Nat)
    (isMember : evaluate (rawSelectTypeMember Ann K) (tape q (packNode 2 [flag,index,dom]) r) ≠ 0)
    (orig : parts (NumberedWindowRootDispatchAlgorithm.fixed S.entries (fixed S K).window.2) q r 2 [flag,index,dom] = true) :
    evaluate (transparentSelectCheck V Ann K) (tape q (packNode 2 [flag,index,dom]) r) = 1 := by
  let p := packNode 2 [flag,index,dom]
  have pView : unpackNode p = some (2,[flag,index,dom]) := NumberedWindowAtomicRawStepFieldProof.nodePacked 2 _
  have lookup := exact_RawSelectLookupCheckNumeric S.entries (fixed S K).window.2 q p r _ pView orig
  have prefixReport := exact_RawSelectPrefixMaskNumeric Ann K S.entries (fixed S K).window.2 q p r _ annotation pView orig
  have branch : evaluate (rawSelectPrefixBranches Ann (selectRoutes K)) (tape q p r) = 1 := by
    change evaluate (rawSelectPrefixMask Ann K) (tape q p r) = 1 at prefixReport
    rwa [rawSelectPrefixMask,evalBranch,if_neg isMember] at prefixReport
  have original : ((flagView flag).any (fun e => (contextView dom).any (fun ds => select e index ds q r))) = true := orig
  cases atFlag : flagView flag with
  | none => simp [atFlag] at original
  | some extra =>
    cases atDomains : contextView dom with
    | none => simp [atFlag,atDomains] at original
    | some da =>
      have selected : select extra index da q r = true := by simpa [atFlag,atDomains] using original
      obtain ⟨f,ann,k,bs,es,ls,a,packed,parsed,atIndex⟩ := acceptedOwner extra index da q r selected
      obtain ⟨flagSmall,flagExact⟩ := numericFlagRead flag extra atFlag
      have parsedHere : unpack (if flag = 0 then bs else es) = some ls := by
        by_cases zero : flag = 0 <;> simpa [flagExact,zero] using parsed
      have qs : (syntaxBits q).1 = true := by
        have acc := selected
        simp only [select,guarded,Bool.and_eq_true] at acc
        exact acc.1.1
      have rs : (syntaxBits r).1 = true := by
        have acc := selected
        simp only [select,guarded,Bool.and_eq_true] at acc
        exact acc.1.2
      apply (checkedOne V Ann K q p r).mpr
      refine ⟨?_,?_,lookup,(strictFlag _ _ _ _ _).mpr flagSmall,?_,?_,branch⟩
      · change evaluate V (q ::ᵥ nil) = 1
        rw [valid q,qs]
        rfl
      · change evaluate V (r ::ᵥ nil) = 1
        rw [valid r,rs]
        rfl
      · change evaluate rawSelectParsed (tape q (packNode 2 [flag,index,dom]) r) ≠ 0
        rw [packed,parseValue,parsedHere]
        simp [encodeResult]
      · change evaluate rawSelectDrop (tape q (packNode 2 [flag,index,dom]) r) ≠ 0
        rw [packed,freshDrop _ _ _ _ _ _ _ _ _ ls parsedHere]
        exact (dropInside index ls).mpr ⟨a,atIndex⟩

private theorem typedRoute (Ann : Program 1) (annotation : AnnotationTypeFit Ann) (K : List Ty)
    (f ann k bs es flag index dom r picked : Nat)
    (seed : evaluate rawSelectSeed (tape (packNode 5 [f,ann,k+1,bs,es]) (packNode 2 [flag,index,dom]) r) = picked)
    (hit : evaluate (rawSelectPrefixBranches Ann (selectRoutes K))
      (tape (packNode 5 [f,ann,k+1,bs,es]) (packNode 2 [flag,index,dom]) r) = 1) :
    ∃ (domains : List Ty) (τ : Ty), ann = encodeTy τ ∧ dom = pack (domains.map encodeTy) ∧
      (annotations picked).1 = (plan ann (domains.map encodeTy)).1 ∧
      applyCopies f k bs es picked (plan ann (domains.map encodeTy)).2 = r := by
  let xs := tape (packNode 5 [f,ann,k+1,bs,es]) (packNode 2 [flag,index,dom]) r
  obtain ⟨domains,τ,_,route⟩ := prefixSome Ann (selectRoutes K) xs hit
  have sourceAnn : evaluate (rawSelectType Ann) xs = (annotations picked).1 := by
    rw [rawSelectType,oneInput,seed]
    exact annotation picked
  have originalAnn : evaluate (frameSlot 1 0) xs = ann := sourceField f ann k bs es _ r 1
  have binder : evaluate (frameSlot 2 1) xs = dom := witnessField _ flag index dom r 2
  have target : evaluate (.projection (2 : Fin 3)) xs = r := rfl
  simp only [rawSelectPrefixTest,bitAnd,eqBit,literalEvaluation,sourceAnn,originalAnn,binder,target] at route
  obtain ⟨typeEQ,ownerEQ,domainEQ,resultEQ⟩ := route
  refine ⟨domains,τ,ownerEQ,domainEQ,?_,?_⟩
  · rw [ownerEQ,exact_ExactArrowPrefix]
    exact typeEQ
  · rw [ownerEQ]
    exact (exact_RawSelectPrefixValues domains τ rawSelectSeed f ann k bs es picked
      (packNode 2 [flag,index,dom]) r seed).symm.trans resultEQ

private theorem rejectMissing (f ann k bs es flag index dom r : Nat)
    (positive : evaluate rawSelectParsed
      (tape (packNode 5 [f,ann,k+1,bs,es]) (packNode 2 [flag,index,dom]) r) ≠ 0) :
    ∃ ls, unpack (if flag = 0 then bs else es) = some ls := by
  rw [parseValue] at positive
  cases parsed : unpack (if flag = 0 then bs else es) with
  | none => exact False.elim (positive (by rw [parsed]; rfl))
  | some ls => exact ⟨ls,rfl⟩

private theorem checkedOwner (q payload r : Nat)
    (h : evaluate rawSelectLookupCheck (tape q payload r) = 1) :
    ∃ f ann k bs es, q = packNode 5 [f,ann,k+1,bs,es] := by
  have source := ((bitAnd (onRaw (header 5 5) 0) (conjunction physicalCopyLabel rawSelectMember) _).mp h).1
  have numericSource := onRawEval (header 5 5) (0 : Fin 3) (tape q payload r)
  have positive : run (header 5 5) q = 1 := by
    rw [numericSource] at source
    exact source
  obtain ⟨fields,view,len⟩ := (exact_CoverHeaderUnpackNode 5 5 q).mp positive
  rcases fields with _ | ⟨f,_ | ⟨ann,_ | ⟨label,_ | ⟨bs,_ | ⟨es,_ | ⟨excess,tail⟩⟩⟩⟩⟩⟩ <;> simp at len
  have paid : evaluate physicalCopyLabel (tape q payload r) = 1 :=
    ((bitAnd physicalCopyLabel rawSelectMember _).mp
      ((bitAnd (onRaw (header 5 5) 0) (conjunction physicalCopyLabel rawSelectMember) _).mp h).2).1
  have packed : q = packNode 5 [f,ann,label,bs,es] := codeOfNode view
  have stamp : label ≠ 0 := by
    unfold physicalCopyLabel at paid
    rw [twoInputs,packed] at paid
    have looked : evaluate (frameSlot 2 0) (tape (packNode 5 [f,ann,label,bs,es]) payload r) = label := by
      rw [frameSlot,atSlot]
      exact fieldPacked _ _ _
    rw [looked] at paid
    change evaluate ltTest (0 ::ᵥ label ::ᵥ nil) = 1 at paid
    rw [exactLessThanEvaluation] at paid
    split at paid <;> omega
  cases label with
  | zero => exact (stamp rfl).elim
  | succ k => exact ⟨f,ann,k,bs,es,packed⟩

private theorem fitReverse (S : Spine.Signature) (K : List Ty) (V Ann : Program 1)
    (valid : ActualRawSyntax V) (annotation : AnnotationTypeFit Ann) (q flag index dom r : Nat)
    (hit : evaluate (transparentSelectCheck V Ann K) (tape q (packNode 2 [flag,index,dom]) r) = 1) :
    parts (NumberedWindowRootDispatchAlgorithm.fixed S.entries (fixed S K).window.2) q r 2 [flag,index,dom] = true := by
  let payload := packNode 2 [flag,index,dom]
  obtain ⟨src,dst,look,flagOK,parserOK,dropOK,prefixReport⟩ := (checkedOne V Ann K q payload r).mp hit
  have flagSmall := (strictFlag q flag index dom r).mp flagOK
  have flagAt := numericFlagInv flag flagSmall
  obtain ⟨f,ann,k,bs,es,shape⟩ := checkedOwner q payload r look
  have qSyntax : (syntaxBits q).1 = true := by
    change evaluate V (q ::ᵥ nil) = 1 at src
    rw [valid q] at src
    simpa using src
  have rSyntax : (syntaxBits r).1 = true := by
    change evaluate V (r ::ᵥ nil) = 1 at dst
    rw [valid r] at dst
    simpa using dst
  subst q
  obtain ⟨ls,parsed⟩ := rejectMissing f ann k bs es flag index dom r parserOK
  have inRange : numbersNumber (ls.drop index) ≠ 0 := by
    rwa [freshDrop _ _ _ _ _ _ _ _ _ ls parsed] at dropOK
  obtain ⟨a,picked⟩ := (dropInside index ls).mp inRange
  have rawSeed := freshPicked f ann k bs es flag index dom r ls a parsed picked
  obtain ⟨domains,τ,ownerEQ,domEQ,typeEQ,dstEQ⟩ :=
    typedRoute Ann annotation K f ann k bs es flag index dom r a rawSeed prefixReport
  have parse' : unpack (if flag ≠ 0 then es else bs) = some ls := by
    by_cases h : flag = 0 <;> simpa [h] using parsed
  change ((flagView flag).any (fun e => (contextView dom).any
    (fun ds => select e index ds (packNode 5 [f,ann,k+1,bs,es]) r))) = true
  rw [flagAt,domEQ,packedTypeCodes]
  change select (flag != 0) index (domains.map encodeTy) (packNode 5 [f,ann,k+1,bs,es]) r = true
  unfold select guarded
  rw [qSyntax,rSyntax,NumberedWindowAtomicRawStepFieldProof.nodePacked]
  simp [body,fromOwner,chosen,parse',picked,typeEQ,dstEQ]

private theorem guardZeroOrOne (q p r : Nat) :
    evaluate (guard 2 3) (tape q p r) = 0 ∨ evaluate (guard 2 3) (tape q p r) = 1 := by
  change evaluate (.composition (nodeGood (literal 1 2) 3) ![.projection 1]) (tape q p r) = 0 ∨
    evaluate (.composition (nodeGood (literal 1 2) 3) ![.projection 1]) (tape q p r) = 1
  rw [oneInput]
  unfold nodeGood
  rw [conjunctionEvaluation]
  split <;> simp

set_option maxHeartbeats 1100000 in
theorem exact_GuardedTransparentSelectLeafFit : GuardedTransparentSelectLeafFit := by
  intro S K V Ann old rules valid annotation oldFit tag q payload r fields view
  by_cases isSelect : tag = 2
  · subst tag
    let xs := tape q payload r
    let member := rawSelectTypeMember Ann K
    let check := transparentSelectCheck V Ann K
    change evaluate (branch (guard 2 3) (constantZero 3) (branch member (old 2) check)) xs =
      (parts rules q r 2 fields).toNat
    by_cases size : fields.length = 3
    · have guardOK : evaluate (guard 2 3) xs = 1 :=
        (exact_LiteralRootGuard 2 3 q payload r).mpr ⟨fields,view,size⟩
      rw [evalBranch,guardOK,if_neg (by decide : (1 : Nat) ≠ 0),evalBranch]
      by_cases listed : evaluate member xs = 0
      · rw [if_pos listed]
        exact oldFit 2 q payload r fields view
      · rw [if_neg listed]
        rcases fields with _ | ⟨flag,_ | ⟨index,_ | ⟨dom,_ | ⟨extra,rest⟩⟩⟩⟩ <;> simp at size
        have pEq : payload = packNode 2 [flag,index,dom] := codeOfNode view
        have active : evaluate member (tape q (packNode 2 [flag,index,dom]) r) ≠ 0 := by
          rw [← pEq]
          exact listed
        have onlyIf : evaluate check xs = 1 ↔ parts rules q r 2 [flag,index,dom] = true := by
          constructor
          · intro positive
            apply fitReverse S K V Ann valid annotation q flag index dom r
            rw [← pEq]
            exact positive
          · intro positive
            have result := fitForward S K V Ann valid annotation q flag index dom r active positive
            rwa [← pEq] at result
        cases original : parts rules q r 2 [flag,index,dom] with
        | true => exact onlyIf.mpr original
        | false =>
          have rejected : evaluate check xs ≠ 1 := fun hit =>
            Bool.noConfusion (original.symm.trans (onlyIf.mp hit))
          change evaluate check xs = 0
          have binary : evaluate check xs = 0 ∨ evaluate check xs = 1 := by
            unfold check transparentSelectCheck
            rw [conjunctionEvaluation]
            split <;> simp
          exact binary.resolve_right rejected
    · have guardOff : evaluate (guard 2 3) xs = 0 := by
        rcases guardZeroOrOne q payload r with off | on
        · exact off
        · obtain ⟨fs,pack,arity⟩ := (exact_LiteralRootGuard 2 3 q payload r).mp on
          have eq : fs = fields := congrArg Prod.snd (Option.some.inj (pack.symm.trans view))
          exact (size (eq ▸ arity)).elim
      rw [evalBranch,guardOff,if_pos rfl]
      change (0 : Nat) = (parts rules q r 2 fields).toNat
      rcases fields with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,rest⟩⟩⟩⟩ <;> simp [parts] at size ⊢
  · rw [guardedTransparentSelectLeaf,if_neg isSelect]
    exact oldFit tag q payload r fields view

#print axioms exact_GuardedTransparentSelectLeafFit

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentSelectNumericProofV1
