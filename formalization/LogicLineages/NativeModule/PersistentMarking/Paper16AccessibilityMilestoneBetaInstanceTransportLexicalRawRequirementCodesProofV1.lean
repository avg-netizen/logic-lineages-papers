module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRawRequirementsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRequirementAlgebraProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesPackedProofV1
import LogicLineages.PersistentMarking.NumberedWindowAtomicRawStepFieldProof
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticNodeProof
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticFieldAlgorithmChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserTableEvaluationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPairingEvaluationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalUnpairEvaluationProof

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRawRequirementCodesProofV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion
open InternalApplicationCertificateConstructors (leftOf rightOf)
open InternalPairingEvaluationProof (exactPairingEvaluation)
open InternalUnpairEvaluationProof (exactUnpairEvaluation)
open NumberedWindowFieldAlgorithm (pack unpack unpackNode)
open NumberedWindowLexicalAlgorithm (Row requirements table termNext argsNext)
open NumberedWindowArithmeticNodeProof (nodeBelow)
open NumberedWindowArithmeticFieldAlgorithmChecks (exact_ExactTaggedNodeCodec)
open NumberedWindowAtomicRawStepFieldProof (codeOfNode unpackPacked)
open NumberedWindowInternalSparseFieldParser (scratchTable scratchRow atRaw)
open NumberedWindowInternalSparseFieldParserTableEvaluationProof (lookupAt)
open NumberedWindowInternalFreshProbeDispatchProgramControlProof (vectorOne)
open InternalEqualityTestEvaluationProof (exactSubtractionEvaluation)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRequirementAlgebraProofV1
  (exact_LexicalComposeTwo)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalFitTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRawRequirementsTargetsV1
open Paper16AccessibilityMilestoneConstructorCoordinatesPackedProofV1 (fieldPacked)
open NumberedWindowInternalSparsePathEnvelope (field)

def encodeRequirementRow (raw : Nat) : Nat :=
  Nat.pair (positiveRequirementCode (requirements raw).1)
    (positiveRequirementCode (requirements raw).2)

theorem exact_LexicalRequirementSourceEarlier {rank raw : Nat} (earlier : raw < rank) :
    (table rank).getD raw default = requirements raw := by
  have length (k : Nat) : (table k).length = k := by
    induction k with
    | zero => rfl
    | succ k ih => simp [table,ih]
  induction rank with
  | zero => omega
  | succ k ih =>
    rw [List.getD_eq_getElem?_getD]
    by_cases before : raw < k
    · simp only [table,List.getElem?_append_left (length k ▸ before)]
      simpa only [List.getD_eq_getElem?_getD] using ih before
    · have endpoint : raw = k := by omega
      subst raw
      change ((table k ++ [requirements k])[k]?).getD default = requirements k
      have same : (table k ++ [requirements k])[k]? = some (requirements k) := by
        simpa only [length] using
          (List.getElem?_concat_length (l := table k) (a := requirements k))
      rw [same]
      rfl

theorem exact_LexicalRequirementFieldRank {raw tag field : Nat} {fs : List Nat}
    (decoded : unpackNode raw = some (tag,fs)) (entry : field ∈ fs) :
    field < raw := by
  rw [codeOfNode decoded,← exact_ExactTaggedNodeCodec.1]
  exact nodeBelow tag fs field entry

theorem exact_LexicalPackedAnnotations (left right : List Nat) : pack left = pack right ↔ left = right := by
  constructor
  · intro same
    exact Option.some.inj ((unpackPacked left).symm.trans ((congrArg unpack same).trans (unpackPacked right)))
  · rintro rfl
    rfl

theorem exact_LexicalRequirementAtRaw (P : Program 1) (i old : Nat) (ps : List.Vector Nat 2) :
    evaluate (atRaw P) (i ::ᵥ old ::ᵥ ps) = evaluate P ((i+1) ::ᵥ nil) := by
  change evaluate P (List.Vector.ofFn fun _ : Fin 1 => i+1) = _
  rw [vectorOne]

theorem exact_LexicalRequirementField (i old j tag : Nat) (ps : List.Vector Nat 2) (fs : List Nat)
    (decoded : unpackNode (i+1) = some (tag,fs)) :
    evaluate (fieldAt j) (i ::ᵥ old ::ᵥ ps) = fs.getD j 0 := by
  unfold fieldAt
  rw [exact_LexicalRequirementAtRaw,codeOfNode decoded]
  change NumberedWindowInternalSparsePathEnvelope.run (field j)
    (NumberedWindowFieldAlgorithm.packNode tag fs) = fs.getD j 0
  rw [fieldPacked]
  clear decoded
  induction j generalizing fs with
  | zero => cases fs <;> rfl
  | succ n ih =>
    cases fs with
    | nil => rfl
    | cons x tail => exact ih tail

theorem exact_LexicalRequirementChild (Base : Program 2) (R key : Program 4)
    (i child : Nat) (ps : List.Vector Nat 2)
    (read : evaluate key (i ::ᵥ evaluate (scratchTable Base R) (i ::ᵥ ps) ::ᵥ ps) = child)
    (smaller : child ≤ i) :
    evaluate (earlierRequirements key) (i ::ᵥ evaluate (scratchTable Base R) (i ::ᵥ ps) ::ᵥ ps) =
      evaluate (scratchRow Base R) (child ::ᵥ ps) := by
  rw [earlierRequirements,exact_LexicalComposeTwo,exact_LexicalComposeTwo,read]
  change evaluate InternalRawListRecursion.lookup
    (evaluate InternalEqualityTest.subtract (child ::ᵥ i ::ᵥ nil) ::ᵥ
      evaluate (scratchTable Base R) (i ::ᵥ ps) ::ᵥ nil) = _
  rw [exactSubtractionEvaluation]
  exact lookupAt Base R ps i child smaller

theorem exact_LexicalRequirementProjections {arity : Nat} (key : Program arity)
    (xs : List.Vector Nat arity) (raw : Nat)
    (value : evaluate key xs = encodeRequirementRow raw) :
    evaluate (leftOf key) xs = positiveRequirementCode (requirements raw).1 ∧
    evaluate (rightOf key) xs = positiveRequirementCode (requirements raw).2 := by
  constructor
  · change evaluate InternalUnpair.left
      (List.Vector.ofFn fun _ : Fin 1 => evaluate key xs) = _
    rw [vectorOne,value,(exactUnpairEvaluation _).1,encodeRequirementRow,Nat.unpair_pair]
  · change evaluate InternalUnpair.right
      (List.Vector.ofFn fun _ : Fin 1 => evaluate key xs) = _
    rw [vectorOne,value,(exactUnpairEvaluation _).2,encodeRequirementRow,Nat.unpair_pair]

#print axioms exact_LexicalRequirementSourceEarlier
#print axioms exact_LexicalRequirementFieldRank
#print axioms exact_LexicalPackedAnnotations
#print axioms exact_LexicalRequirementField
#print axioms exact_LexicalRequirementAtRaw
#print axioms exact_LexicalRequirementChild
#print axioms exact_LexicalRequirementProjections

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRawRequirementCodesProofV1
