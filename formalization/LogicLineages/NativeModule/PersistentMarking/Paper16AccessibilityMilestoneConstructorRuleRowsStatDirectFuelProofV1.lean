module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatDirectFuelTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatFuelEvalProofV1
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticFieldAlgorithmChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchProgramControlProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairEvaluationProof
import LogicLineages.ComputabilityKnowledge.GorbowPRProgramProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestEvaluationProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatDirectFuelProofV1

open LogicLineages.ComputabilityKnowledge GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalEqualityTestEvaluationProof (vectorOne vectorTwo)
open NumberedWindowArithmeticDirectCode (encodeDirectWitness encodeInsertion)
open NumberedWindowArithmeticFields (encodeNode encodeFields)
open NumberedWindowArithmeticFieldAlgorithmChecks (exact_ExactTaggedNodeCodec)
open NumberedWindowArithmeticWitnessListCode (encodeListOf)
open NumberedWindowFieldAlgorithm (pack packNode)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeDispatchProgramControlProof (literalEvaluation)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalSparsePairEvaluationProof (consValue)
open NumberedWindowPairAlgorithm (pair)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatDirectFuelTargetsV1
open Paper16AccessibilityMilestoneConstructorRuleRowsStatFuelTargetsV1 (statPathFuel markPathBound markHopBound)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatFuelEvalProofV1 (exact_StatPathFuelEvaluation)

private theorem cell {n : Nat} (p q : Program n) (xs : List.Vector Nat n) :
    evaluate (consOf p q) xs = pair (evaluate p xs) (evaluate q xs)+1 := by
  unfold consOf
  rw [evaluate,vectorTwo]
  exact consValue _ _

private theorem repetition (n entry : Nat) :
    evaluate (.recursion (constantZero 1) (consOf (.projection 2) (.projection 1)))
      (n ::ᵥ entry ::ᵥ nil) = markPathBound entry n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Proof.recursionSuccessor]
    change evaluate (consOf (.projection 2) (.projection 1))
      (n ::ᵥ evaluate (.recursion (constantZero 1) (consOf (.projection 2) (.projection 1)))
        (n ::ᵥ entry ::ᵥ nil) ::ᵥ entry ::ᵥ nil) = _
    rw [ih,cell] <;> rfl

theorem exact_StatDirectFuelEvaluation : StatDirectFuelEvaluation := by
  intro n c t
  let cap : Program 3 := .projection 0
  let ctx : Program 3 := .projection 1
  let ty : Program 3 := .projection 2
  let z := constantZero 3
  let address := consOf (literal 3 3) (consOf ctx (consOf ty (consOf cap z)))
  let path := Program.composition statPathFuel (fun _ => cap)
  let row := consOf (literal 3 4) (consOf address (consOf address (consOf path z)))
  let loop := Program.recursion (constantZero 1) (consOf (.projection 2) (.projection 1))
  let keys := Program.composition loop ![cap,address]
  let rows := Program.composition loop ![cap,row]
  let w := consOf (literal 3 5) (consOf keys (consOf keys (consOf rows z)))
  let xs := n ::ᵥ c ::ᵥ t ::ᵥ nil
  have capValue : evaluate cap xs = n := rfl
  have ctxValue : evaluate ctx xs = c := rfl
  have tyValue : evaluate ty xs = t := rfl
  have zero : evaluate z xs = 0 := rfl
  have addressValue : evaluate address xs = addressCap n c t := by
    simp only [address,cell,literalEvaluation,capValue,ctxValue,tyValue,zero,addressCap,packNode,pack]
  have pathValue : evaluate path xs = markPathBound (markHopBound n) (n+1)+1 := by
    change evaluate statPathFuel (n ::ᵥ nil) = _
    exact exact_StatPathFuelEvaluation n
  have rowValue : evaluate row xs = insertionCap n c t := by
    simp only [row,cell,literalEvaluation,addressValue,zero,pathValue,insertionCap,packNode,pack]
  have runs (p : Program 3) :
      evaluate (.composition loop ![cap,p]) xs = markPathBound (evaluate p xs) n := by
    rw [evaluate,vectorTwo]
    change evaluate loop (n ::ᵥ evaluate p xs ::ᵥ nil) = _
    exact repetition n _
  have keyValue : evaluate keys xs = markPathBound (addressCap n c t) n :=
    (runs address).trans (congrArg (fun a => markPathBound a n) addressValue)
  have rowsValue : evaluate rows xs = markPathBound (insertionCap n c t) n :=
    (runs row).trans (congrArg (fun a => markPathBound a n) rowValue)
  have wValue : evaluate w xs = statWitnessCap n c t := by
    simp only [w,cell,literalEvaluation,keyValue,rowsValue,zero,statWitnessCap,packNode,pack]
  change evaluate (.composition .succ (fun _ => w)) xs = _
  rw [evaluate,vectorOne]
  exact congrArg (·+1) wValue

private theorem pairLe {x y u v : Nat} (hx : x ≤ u) (hy : y ≤ v) : pair x y ≤ pair u v := by
  have sum := Nat.add_le_add hx hy
  exact Nat.add_le_add (Nat.mul_le_mul sum sum) hx

private theorem repeatMonotone (entry : Nat) : Monotone (markPathBound entry) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [markPathBound]
  let tail := markPathBound entry n
  have square : tail ≤ pair 0 tail := by
    change tail ≤ (0+tail)*(0+tail)+0
    simpa only [Nat.zero_add,Nat.add_zero] using Nat.le_mul_self tail
  exact (square.trans (pairLe (Nat.zero_le entry) (Nat.le_refl tail))).trans (Nat.le_succ _)

private theorem listBound (cap : Nat) (xs : List Nat) (every : ∀ x ∈ xs, x ≤ cap) :
    encodeFields xs ≤ markPathBound cap xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x rest ih =>
    exact Nat.add_le_add_right
      (pairLe (every x List.mem_cons_self) (ih (fun a m => every a (List.mem_cons_of_mem _ m)))) 1

private theorem fieldsLe {a b : List Nat} (hs : List.Forall₂ (· ≤ ·) a b) :
    encodeFields a ≤ encodeFields b := by
  induction hs with
  | nil => exact Nat.le_refl _
  | cons h _ ih => exact Nat.add_le_add_right (pairLe h ih) 1

private theorem nodeLe (tag : Nat) {a b : List Nat} (hs : List.Forall₂ (· ≤ ·) a b) :
    encodeNode tag a ≤ encodeNode tag b :=
  Nat.add_le_add_right (pairLe (Nat.le_refl _) (fieldsLe hs)) 1

theorem exact_StatDirectWithinFuel : StatDirectWithinFuel := by
  intro cap ctx ty w keepLen remLen insLen kept removed inserted
  let addr := addressCap cap ctx ty
  let row := insertionCap cap ctx ty
  have keep := (listBound addr w.kept kept).trans (repeatMonotone addr keepLen)
  have rem := (listBound addr w.removed removed).trans (repeatMonotone addr remLen)
  have array : ∀ x ∈ w.inserted.map encodeInsertion, x ≤ row := by
    intro x seen
    obtain ⟨e,present,rfl⟩ := List.mem_map.mp seen
    obtain ⟨tar,dom,path⟩ := inserted e present
    rw [exact_StatPathFuelEvaluation] at path
    unfold row insertionCap
    rw [← exact_ExactTaggedNodeCodec.1]
    exact nodeLe 4 (.cons tar (.cons dom (.cons path.le .nil)))
  have rows := (listBound row (w.inserted.map encodeInsertion) array).trans
    (repeatMonotone row (by simpa only [List.length_map] using insLen))
  rw [exact_StatDirectFuelEvaluation,statWitnessCap,← exact_ExactTaggedNodeCodec.1]
  exact Nat.lt_succ_of_le (nodeLe 5 (.cons keep (.cons rem (.cons rows .nil))))

#print axioms exact_StatDirectFuelEvaluation
#print axioms exact_StatDirectWithinFuel

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatDirectFuelProofV1
