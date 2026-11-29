module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLambdaAtomExchangeTargetsV1
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticExchangeChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticTermCodeChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticFieldAlgorithmChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticNodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonLambdaRowsNumericProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLambdaLexicalGateNumericProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeMemoStepDataProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchProgramControlProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceCalibrationProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLambdaAtomExchangeNumericProofV1

open LogicLineages.ComputabilityKnowledge GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion
open InternalAcceptanceCalibrationProof (actualConjunctionEvaluation evalBranch)
open NumberedWindowInternalSparsePathEnvelope (run nodeGood applyUnary field)
open NumberedWindowInternalSparsePathEnvelopeArityEvaluationProof (applyValue nodeArity)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeDispatchProgramControlProof (literalEvaluation)
open NumberedWindowInternalLiteralBetaLeafProof (rawLambdaShape)
open NumberedWindowInternalLiteralSingletonLambdaRowsNumericProof (exact_LiteralLambdaShape)
open NumberedWindowInternalLiteralLambdaLexicalGateNumericProof (evalLiteralLambdaFields)
open NumberedWindowInternalAuxExchangeMemoStepDataProof (conjunctionOne)
open NumberedWindowArithmeticFieldAlgorithmChecks (exact_ExactTaggedNodeCodec)
open NumberedWindowArithmeticNodeProof (nodeRound)
open NumberedWindowArithmeticTermCode (encodeTerm decodeTerm)
open NumberedWindowArithmeticTermCodeChecks (exact_TermCodec)
open NumberedWindowArithmeticExchangeAtomsTargets (pairs)
open NumberedWindowArithmeticExchangeChecks (exact_DecodedContextualExchange)
open NumberedWindowFieldAlgorithm (unpackNode)
open NumberedWindowPrimaryExchangeBits (exchangeBit)
open NumberedWindowExchangeAlgorithm (bits)
open NumberedWindowSyntax (NTerm)
open Paper16AccessibilityMilestoneBetaInstanceTransportLambdaAtomExchangeTargetsV1

private theorem atomTagNoExchange (S : Spine.Signature) (K : List Ty) (atom : AtomicBody)
    (q r : NTerm) (tagged : ∃ fs, unpackNode (encodeTerm q) = some (atom.tag,fs)) :
    exchangeBit S K q r = false ∧ exchangeBit S K r q = false := by
  cases atom <;> cases q <;>
    simp [AtomicBody.tag,encodeTerm,← exact_ExactTaggedNodeCodec.2,nodeRound] at tagged
  all_goals cases r <;> exact ⟨rfl,rfl⟩

private theorem literalAtomLambda (atom : AtomicBody) (raw : Nat)
    (accepted : run (lambdaAtomShape atom) raw = 1) :
    ∃ ty body fs, unpackNode raw = some (2,[ty,body]) ∧
      unpackNode body = some (atom.tag,fs) := by
  let bodyTest := applyUnary (nodeGood (literal 1 atom.tag) atom.arity) (field 1)
  have check := (conjunctionOne rawLambdaShape bodyTest (raw ::ᵥ nil)).mp accepted
  obtain ⟨ty,body,shaped⟩ := (exact_LiteralLambdaShape raw).mp check.1
  have selector : run (field 1) raw = body := (evalLiteralLambdaFields raw ty body shaped).2
  have atBody : run (nodeGood (literal 1 atom.tag) atom.arity) body = 1 := by
    have reported : run bodyTest raw = 1 := check.2
    simpa only [bodyTest,applyValue,selector] using reported
  obtain ⟨fields,decoded,_⟩ :=
    (nodeArity _ atom.arity body atom.tag (literalEvaluation 1 atom.tag (body ::ᵥ nil))).mp atBody
  exact ⟨ty,body,fields,shaped,decoded⟩

private theorem lambdaNoExchange (S : Spine.Signature) (K : List Ty) (atom : AtomicBody)
    (q r : NTerm) (shape : run (lambdaAtomShape atom) (encodeTerm q) = 1) :
    exchangeBit S K q r = false ∧ exchangeBit S K r q = false := by
  obtain ⟨t,code,fs,node,fields⟩ := literalAtomLambda atom (encodeTerm q) shape
  cases q <;> simp [encodeTerm,← exact_ExactTaggedNodeCodec.2,nodeRound] at node
  case lam dom child =>
    rcases node with ⟨_,rfl⟩
    cases r <;> try exact ⟨rfl,rfl⟩
    case lam dom' child' =>
      obtain ⟨left,right⟩ := atomTagNoExchange S K atom child child' ⟨fs,fields⟩
      simp [exchangeBit,left,right]

private theorem bitNoExchange (S : Spine.Signature) (K : List Ty) (atom : AtomicBody)
    (q r : Nat) (found : run (lambdaAtomShape atom) q = 1) :
    (bits (pairs S K) q r).1 = false ∧ (bits (pairs S K) r q).1 = false := by
  rw [exact_DecodedContextualExchange S K q r,exact_DecodedContextualExchange S K r q]
  cases left : decodeTerm q with
  | none => simp [left]
  | some a =>
    cases right : decodeTerm r with
    | none => simp [left,right]
    | some b =>
      have tagged : run (lambdaAtomShape atom) (encodeTerm a) = 1 := by
        rw [(exact_TermCodec.1 q a).mp left]
        exact found
      simpa only [left,right,Option.any_some] using lambdaNoExchange S K atom a b tagged

private theorem bit (atom : AtomicBody) (q : Nat) :
    run (lambdaAtomShape atom) q = 0 ∨ run (lambdaAtomShape atom) q = 1 := by
  unfold lambdaAtomShape run
  rw [actualConjunctionEvaluation]
  split <;> simp

theorem exact_LambdaAtomEdgeFrontCalibrated : LambdaAtomEdgeFrontCalibrated := by
  intro S K atom X numerical q r
  let xs := q ::ᵥ r ::ᵥ nil
  have fit : evaluate X xs = ((bits (pairs S K) q r).1).toNat := numerical q r
  change evaluate (lambdaAtomEdgeFront atom X) xs = _
  rw [lambdaAtomEdgeFront,actualConjunctionEvaluation,fit]
  cases h : (bits (pairs S K) q r).1 with
  | false => simp
  | true =>
    have noQ : run (lambdaAtomShape atom) q = 0 := by
      rcases bit atom q with zero | yes
      · exact zero
      · rw [(bitNoExchange S K atom q r yes).1] at h
        contradiction
    have noR : run (lambdaAtomShape atom) r = 0 := by
      rcases bit atom r with zero | yes
      · exact zero
      · rw [(bitNoExchange S K atom r q yes).2] at h
        contradiction
    have left : evaluate (notLambdaAtomAt atom 0) xs = 1 := by
      rw [notLambdaAtomAt,evalBranch]
      change (if run (lambdaAtomShape atom) q = 0 then 1 else 0) = 1
      rw [noQ]
      rfl
    have right : evaluate (notLambdaAtomAt atom 1) xs = 1 := by
      rw [notLambdaAtomAt,evalBranch]
      change (if run (lambdaAtomShape atom) r = 0 then 1 else 0) = 1
      rw [noR]
      rfl
    rw [actualConjunctionEvaluation,left,right]
    rfl

#print axioms exact_LambdaAtomEdgeFrontCalibrated

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLambdaAtomExchangeNumericProofV1
