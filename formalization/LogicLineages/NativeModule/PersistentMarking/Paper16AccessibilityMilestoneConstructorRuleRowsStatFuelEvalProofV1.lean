module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatFuelTargetsV1
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticFieldAlgorithmChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchProgramControlProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairEvaluationProof
import LogicLineages.ComputabilityKnowledge.GorbowPRProgramProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestEvaluationProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatFuelEvalProofV1

open LogicLineages.ComputabilityKnowledge GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalEqualityTestEvaluationProof (vectorOne vectorTwo)
open NumberedWindowArithmeticFieldAlgorithmChecks (exact_ExactTaggedNodeCodec)
open NumberedWindowArithmeticRawRootCode (encodeRoot)
open NumberedWindowArithmeticRawWitnessCode (encodeWitness)
open NumberedWindowFieldAlgorithm (pack packNode)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeDispatchProgramControlProof (literalEvaluation)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalSparsePairEvaluationProof (consValue)
open NumberedWindowPairAlgorithm (pair)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatFuelTargetsV1

private theorem cell {n : Nat} (p q : Program n) (xs : List.Vector Nat n) :
    evaluate (consOf p q) xs = pair (evaluate p xs) (evaluate q xs)+1 := by
  unfold consOf
  rw [evaluate,vectorTwo]
  exact consValue _ _

private theorem witnessEvaluation (cap : Nat) :
    evaluate wrappedWitnessProgram (cap ::ᵥ nil) = wrappedBound cap cap := by
  let Z := constantZero 1
  let mark := consOf Z (consOf .succ Z)
  let base := consOf Z (consOf mark Z)
  let step := consOf (literal 3 1) (consOf (.projection 1) (constantZero 3))
  let loop := Program.recursion base step
  have bz : evaluate Z (cap ::ᵥ nil) = 0 := rfl
  have inc : evaluate .succ (cap ::ᵥ nil) = cap+1 := rfl
  have init : evaluate base (cap ::ᵥ nil) = markBound cap := by
    simp only [base,mark,cell,bz,inc,markBound,encodeWitness,encodeRoot,
      exact_ExactTaggedNodeCodec.1,packNode,pack]
  have next (k p : Nat) : evaluate step (k ::ᵥ p ::ᵥ cap ::ᵥ nil) = packNode 1 [p] := by
    let xs := k ::ᵥ p ::ᵥ cap ::ᵥ nil
    have bz : evaluate (constantZero 3) xs = 0 := rfl
    have prev : evaluate (.projection 1) xs = p := rfl
    change evaluate step xs = _
    simp only [step,cell,bz,prev,literalEvaluation,packNode,pack]
  have computed (n : Nat) : evaluate loop (n ::ᵥ cap ::ᵥ nil) = wrappedBound cap n := by
    induction n with
    | zero => exact init
    | succ n ih =>
      change evaluate (.recursion base step) (n.succ ::ᵥ cap ::ᵥ nil) = _
      rw [Proof.recursionSuccessor]
      change evaluate step (n ::ᵥ evaluate loop (n ::ᵥ cap ::ᵥ nil) ::ᵥ cap ::ᵥ nil) = _
      rw [ih,next,wrappedBound]
  change evaluate (.composition loop ![.projection 0,.projection 0]) (cap ::ᵥ nil) = _
  rw [evaluate,vectorTwo]
  exact computed cap

theorem exact_StatPathFuelEvaluation : StatPathFuelEvaluation := by
  intro cap
  let raw : Program 1 := .projection 0
  let z := constantZero 1
  let edge := consOf (literal 1 1) (consOf raw (consOf raw (consOf wrappedWitnessProgram z)))
  let hop := consOf (literal 1 2) (consOf raw (consOf edge z))
  let step : Program 3 := consOf (.projection 2) (.projection 1)
  let scan := Program.recursion (constantZero 1) step
  let xs := cap ::ᵥ nil
  have bz : evaluate z xs = 0 := rfl
  have code : evaluate raw xs = cap := rfl
  have W : evaluate wrappedWitnessProgram xs = wrappedBound cap cap := witnessEvaluation cap
  have hopValue : evaluate hop xs = markHopBound cap := by
    simp only [hop,edge,cell,literalEvaluation,bz,code,W,markHopBound,packNode,pack]
  have unfoldScan (n h : Nat) :
      evaluate scan (n ::ᵥ h ::ᵥ nil) = markPathBound h n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change evaluate (.recursion (constantZero 1) step) (n.succ ::ᵥ h ::ᵥ nil) = _
      rw [Proof.recursionSuccessor]
      change evaluate step (n ::ᵥ evaluate scan (n ::ᵥ h ::ᵥ nil) ::ᵥ h ::ᵥ nil) = _
      rw [ih]
      change evaluate (consOf (.projection 2) (.projection 1))
        (n ::ᵥ markPathBound h n ::ᵥ h ::ᵥ nil) = _
      rw [cell] <;> rfl
  change evaluate (.composition .succ ![.composition scan ![.succ,hop] ]) xs = _
  rw [evaluate,vectorOne]
  change evaluate (.composition scan ![.succ,hop]) xs + 1 = _
  rw [evaluate,vectorTwo]
  change evaluate scan ((cap+1) ::ᵥ evaluate hop xs ::ᵥ nil) + 1 = _
  rw [hopValue,unfoldScan]

#print axioms exact_StatPathFuelEvaluation

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatFuelEvalProofV1
