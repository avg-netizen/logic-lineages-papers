module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsSelectValuesTargetsV4
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesPackedProofV1
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticExchangeAtomsChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticFieldAlgorithmChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchProgramControlProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFunctionalRawUnionNumericProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeArityEvaluationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestEvaluationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceCalibrationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionEvaluationProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsSelectValuesProofV4

open LogicLineages.ComputabilityKnowledge GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceCalibrationProof (evalBranch actualConjunctionEvaluation)
open ID1Completion.InternalEqualityTest (predecessor equalityTest)
open ID1Completion.InternalEqualityTestEvaluationProof (exactPredecessorEvaluation exactEqualityEvaluation)
open ID1Completion.InternalRawListRecursion (lookup)
open ID1Completion.InternalRawListRecursionEvaluationProof (lookupConsZero lookupConsSuccessor)
open NumberedMultisetNumeric (numbersNumber)
open NumberedWindowArithmeticBinderCode (encodeBinders)
open NumberedWindowArithmeticExchangeAtomsChecks (exact_EncodedArguments)
open NumberedWindowArithmeticFieldAlgorithmChecks (exact_ExactTaggedNodeCodec)
open NumberedWindowArithmeticFields (encodeNode)
open NumberedWindowArithmeticHeadCode (encodeHead)
open NumberedWindowArithmeticRawRootCode (encodeFlag encodeRoot)
open NumberedWindowArithmeticRawWitnessCode (encodeWitness)
open NumberedWindowArithmeticTermCode (encodeTerm encodeArgs)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowFieldAlgorithm (pack packNode)
open NumberedWindowInternalDirectTypedListTargets (parsedPayload)
open NumberedWindowInternalFreshProbeDispatchProgramControlProof
  (compositeOne compositeTwo literalEvaluation)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalFunctionalRawUnionNumericProof (exact_ParsedPayloadOnList)
open NumberedWindowInternalSparsePairEvaluationProof (consValue)
open NumberedWindowInternalSparsePathEnvelope (field run)
open NumberedWindowInternalSparsePathEnvelopeArityEvaluationProof (applyValue)
open NumberedWindowPairAlgorithm (pair)
open NumberedWindowSyntax (NTerm NArgs)
open Paper16AccessibilityMilestoneConstructorCoordinatesPackedProofV1 (fieldPacked)
open Paper16AccessibilityMilestoneConstructorRuleRowsSelectTapeTargetsV3
open Paper16AccessibilityMilestoneConstructorRuleRowsSelectValuesTargetsV4

private theorem binderPacked (domains : List Ty) : encodeBinders domains = pack (domains.map encodeTy) := by
  induction domains with
  | nil => rfl
  | cons σ domains ih =>
    change pair (encodeTy σ) (encodeBinders domains) + 1 =
      pair (encodeTy σ) (pack (domains.map encodeTy)) + 1
    rw [ih]

private theorem originalLookup (args : NArgs) (index : Nat) (q : NTerm)
    (found : args.get index = some q) :
    evaluate lookup (index ::ᵥ numbersNumber (args.toList.map encodeTerm) ::ᵥ nil) = encodeTerm q := by
  induction index generalizing args with
  | zero =>
    cases args with
    | nil => cases found
    | cons a tail =>
      change some a = some q at found
      cases found
      exact lookupConsZero _ _
  | succ index ih =>
    cases args with
    | nil => cases found
    | cons a tail =>
      change tail.get index = some q at found
      change evaluate lookup ((index+1) ::ᵥ
        (1 + Nat.pair (encodeTerm a) (numbersNumber (tail.toList.map encodeTerm))) ::ᵥ nil) = _
      rw [lookupConsSuccessor]
      exact ih tail found

private theorem compOne {n : Nat} (p : Program 1) (a : Program n) (xs : List.Vector Nat n) :
    evaluate (.composition p ![a]) xs = evaluate p (evaluate a xs ::ᵥ nil) :=
  compositeOne p a xs

private theorem compTwo {n : Nat} (p : Program 2) (a b : Program n) (xs : List.Vector Nat n) :
    evaluate (.composition p ![a,b]) xs = evaluate p (evaluate a xs ::ᵥ evaluate b xs ::ᵥ nil) :=
  compositeTwo p a b xs

private theorem eqSelf (n : Nat) : evaluate equalityTest (n ::ᵥ n ::ᵥ nil) = 1 := by
  rw [exactEqualityEvaluation n n,if_pos rfl]

private theorem predSucc (n : Nat) : evaluate predecessor ((n+1) ::ᵥ nil) = n :=
  exactPredecessorEvaluation (n+1)

private theorem consOfValue {n : Nat} (p q : Program n) (xs : List.Vector Nat n) :
    evaluate (consOf p q) xs = pair (evaluate p xs) (evaluate q xs) + 1 := by
  rw [consOf,compositeTwo]
  exact consValue _ _

theorem exact_OriginalSelectTapeValues : OriginalSelectTapeValues := by
  intro ctx τ f k bs es extra index domains r xs
  let rawFields := [encodeHead f,encodeTy τ,k+1,encodeArgs bs,encodeArgs es]
  let payloadFields := [encodeFlag extra,index,encodeBinders domains]
  have getRaw (slot : Nat) :
      evaluate (selectRawField slot) xs = (rawFields.drop slot).headD 0 := by
    rw [selectRawField,compOne]
    change run (field slot) (encodeNode 5 rawFields) = _
    rw [exact_ExactTaggedNodeCodec.1]
    exact fieldPacked 5 rawFields slot
  have getPayload (slot : Nat) :
      evaluate (selectPayloadField slot) xs = (payloadFields.drop slot).headD 0 := by
    rw [selectPayloadField,compOne]
    change run (NumberedWindowInternalSparsePathEnvelope.applyUnary (field slot) (field 0))
      (encodeNode 0 [encodeNode 2 payloadFields]) = _
    rw [applyValue,exact_ExactTaggedNodeCodec.1,fieldPacked]
    change run (field slot) (encodeNode 2 payloadFields) = _
    rw [exact_ExactTaggedNodeCodec.1]
    exact fieldPacked 2 payloadFields slot
  have flag : evaluate (selectPayloadField 0) xs = encodeFlag extra := getPayload 0
  have idx : evaluate (selectPayloadField 1) xs = index := getPayload 1
  have ds : evaluate (selectPayloadField 2) xs = encodeBinders domains := getPayload 2
  have name : evaluate (selectRawField 0) xs = encodeHead f := getRaw 0
  have lev : evaluate (selectRawField 2) xs = k+1 := getRaw 2
  have base : evaluate (selectRawField 3) xs = encodeArgs bs := getRaw 3
  have extras : evaluate (selectRawField 4) xs = encodeArgs es := getRaw 4
  have ty : evaluate (.projection (1 : Fin 5)) xs = encodeTy τ := rfl
  have empty : evaluate (constantZero 5) xs = 0 := rfl
  have lookupAt (slot : Nat) (as : NArgs) (q : NTerm)
      (read : evaluate (selectRawField slot) xs = encodeArgs as) (found : as.get index = some q) :
      evaluate (.composition lookup ![selectPayloadField 1,
        .composition parsedPayload ![selectRawField slot] ]) xs = encodeTerm q := by
    rw [compTwo,idx,compOne,read,
      exact_ParsedPayloadOnList _ _ (exact_EncodedArguments as)]
    exact originalLookup as index q found
  refine ⟨?_,?_,?_⟩
  · rw [selectRouteWitness,actualConjunctionEvaluation]
    simp only [compTwo,ty,ds,literalEvaluation,binderPacked,eqSelf,eq_self,and_self,ite_true]
  · intro q found
    rw [selectedSeed,evalBranch,flag]
    cases extra with
    | false => exact lookupAt 3 bs q base found
    | true => exact lookupAt 4 es q extras found
  · intro σ
    change evaluate (lowerSeed σ) xs = encodeNode 5
      [encodeHead f,encodeTy σ,k,encodeArgs bs,encodeArgs es]
    rw [exact_ExactTaggedNodeCodec.1]
    simp only [lowerSeed,consOfValue,literalEvaluation,name,base,extras,compOne,
      lev,predSucc,empty,packNode,pack]

#print axioms exact_OriginalSelectTapeValues

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsSelectValuesProofV4
