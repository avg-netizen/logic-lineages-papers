module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsLowerPathFuelTargetsV1
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticLeastClassChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticFieldAlgorithmChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowApplicationDomainProof
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowNumberedDomainProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchProgramControlProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairEvaluationProof
import LogicLineages.ComputabilityKnowledge.GorbowPRProgramProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestEvaluationProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsLowerPathFuelProofV1

open LogicLineages.ComputabilityKnowledge GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalEqualityTestEvaluationProof (vectorOne vectorTwo)
open NumberedWindowApplicationDomainProof (rootInWindow)
open NumberedWindowArithmeticFieldAlgorithmChecks (exact_ExactTaggedNodeCodec)
open NumberedWindowArithmeticFields (encodeNode encodeFields)
open NumberedWindowArithmeticHeadCode (encodeHead)
open NumberedWindowArithmeticLeastClass (finiteC leastCode)
open NumberedWindowArithmeticLeastClassChecks (exact_LeastCodeSpecification)
open NumberedWindowArithmeticPathCode (encodeClassEdge encodeClassHop encodeClassPath)
open NumberedWindowArithmeticTermCode (encodeTerm encodeArgs)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowArithmeticWitnessListCode (encodeListOf)
open NumberedWindowClassPathWitnessBits (ClassHop)
open NumberedWindowDomain (InWindow)
open NumberedWindowFieldAlgorithm (pack packNode)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeDispatchProgramControlProof (literalEvaluation)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalSparsePairEvaluationProof (consValue)
open NumberedWindowNumberedDomainProof (parts numbered)
open NumberedWindowPairAlgorithm (pair)
open NumberedWindowSyntax (NTerm NArgs)
open Paper16AccessibilityMilestoneConstructorRuleRowsLowerPathTargetsV2 (lowerClassHops)
open Paper16AccessibilityMilestoneConstructorRuleRowsLowerPathFuelTargetsV1

private theorem pairLe {u v x y : Nat} (hu : u ≤ x) (hv : v ≤ y) : pair u v ≤ pair x y := by
  have sum := Nat.add_le_add hu hv
  exact Nat.add_le_add (Nat.mul_le_mul sum sum) hu

private theorem encodeFieldsLe {xs ys : List Nat} (fields : List.Forall₂ (· ≤ ·) xs ys) :
    encodeFields xs ≤ encodeFields ys := by
  induction fields with
  | nil => exact Nat.le_refl _
  | cons h _ ih =>
    exact Nat.add_le_add_right (pairLe h ih) 1

private theorem encodeNodeLe {tag : Nat} {xs ys : List Nat} (fields : List.Forall₂ (· ≤ ·) xs ys) :
    encodeNode tag xs ≤ encodeNode tag ys :=
  Nat.add_le_add_right (pairLe (Nat.le_refl _) (encodeFieldsLe fields)) 1

private theorem termCodeLe (f : Head) (τ : Ty) (bs es : NArgs) {k l : Nat} (h : k ≤ l) :
    encodeTerm (.numbered f τ k bs es) ≤ encodeTerm (.numbered f τ l bs es) := by
  change encodeNode 5 [encodeHead f,encodeTy τ,k,encodeArgs bs,encodeArgs es] ≤
    encodeNode 5 [encodeHead f,encodeTy τ,l,encodeArgs bs,encodeArgs es]
  exact encodeNodeLe (.cons (Nat.le_refl _) (.cons (Nat.le_refl _)
    (.cons h (.cons (Nat.le_refl _) (.cons (Nat.le_refl _) .nil)))))

private theorem hopCodeLe (cap mid : Nat) (q r : NTerm)
    (hc : mid ≤ cap) (hq : encodeTerm q ≤ cap) (hr : encodeTerm r ≤ cap) :
    encodeClassHop ⟨mid,⟨q,r,.root .lower⟩⟩ ≤ hopBound cap := by
  simp only [encodeClassHop,encodeClassEdge,hopBound,← exact_ExactTaggedNodeCodec.1]
  exact encodeNodeLe (.cons hc (.cons (encodeNodeLe (.cons hq (.cons hr (.cons (Nat.le_refl _) .nil)))) .nil))

theorem exact_LowerWitnessFuelEvaluation : LowerWitnessFuelEvaluation := by
  intro count raw
  let Z := constantZero 3
  let R : Program 3 := .projection 2
  let previous : Program 3 := .projection 1
  let edge := consOf (literal 3 1) (consOf R (consOf R (consOf (literal 3 lowerCode) Z)))
  let hop := consOf (literal 3 2) (consOf R (consOf edge Z))
  let step := consOf hop previous
  let P := Program.recursion (constantZero 1) step
  have evalStep (k p : Nat) : evaluate step (k ::ᵥ p ::ᵥ raw ::ᵥ nil) = pair (hopBound raw) p + 1 := by
    let v := k ::ᵥ p ::ᵥ raw ::ᵥ nil
    have cell (a b : Program 3) : evaluate (consOf a b) v = pair (evaluate a v) (evaluate b v) + 1 := by
      unfold consOf
      rw [evaluate,vectorTwo]
      exact consValue _ _
    have prev : evaluate previous v = p := rfl
    have n : evaluate R v = raw := rfl
    have z : evaluate Z v = 0 := rfl
    change evaluate step v = _
    simp only [step,hop,edge,cell,prev,n,z,literalEvaluation,hopBound,packNode,pack]
  have evalLoop : evaluate P (count ::ᵥ raw ::ᵥ nil) = pathBound raw count := by
    induction count with
    | zero => rfl
    | succ k ih =>
      change evaluate (.recursion (constantZero 1) step) (k.succ ::ᵥ raw ::ᵥ nil) = _
      rw [Proof.recursionSuccessor]
      change evaluate step (k ::ᵥ evaluate P (k ::ᵥ raw ::ᵥ nil) ::ᵥ raw ::ᵥ nil) = _
      rw [ih,evalStep,pathBound]
  change evaluate (.composition .succ ![P]) (count ::ᵥ raw ::ᵥ nil) = _
  rw [evaluate,vectorOne]
  change evaluate P (count ::ᵥ raw ::ᵥ nil) + 1 = _
  rw [evalLoop]

private theorem bounded (S : Spine.Signature) (K Γ : List Ty) (f : Head) (τ : Ty) (bs es : NArgs)
    (k l cap : Nat) (hops : List ClassHop) (closed : DecisionSourceUniverse.Closed K)
    (before : InWindow S K (finiteC Γ) τ (.numbered f τ k bs es))
    (top : encodeTerm (.numbered f τ k bs es) ≤ cap)
    (computed : lowerClassHops S K Γ f τ bs es k l = some hops) :
    l ≤ k ∧ encodeClassPath hops ≤ pathBound cap (k-l) := by
  induction k generalizing hops with
  | zero =>
    simp only [lowerClassHops] at computed
    split at computed
    · rename_i equal
      subst l
      cases computed
      exact ⟨Nat.le_refl 0,Nat.le_refl 0⟩
    · cases computed
  | succ k ih =>
    by_cases done : l = k+1
    · subst l
      simp only [lowerClassHops,if_pos rfl] at computed
      cases computed
      exact ⟨Nat.le_refl _,Nat.zero_le _⟩
    · let q := NTerm.numbered f τ (k+1) bs es
      let r := NTerm.numbered f τ k bs es
      obtain ⟨base,extras,head,gb,ge⟩ := parts before
      have next : InWindow S K (finiteC Γ) τ r :=
        numbered base extras head (closed τ (rootInWindow before)) gb ge
      obtain ⟨mid,_,least,_,_,_,_,small,_⟩ := exact_LeastCodeSpecification S K Γ τ r closed next
      have rLe : encodeTerm r ≤ cap := (termCodeLe f τ bs es (Nat.le_succ k)).trans top
      have midLe := (small r (.refl next.1)).trans rLe
      simp only [lowerClassHops,if_neg done,show leastCode S K Γ τ (.numbered f τ k bs es) =
        some mid from least,Option.bind_some] at computed
      cases decision : lowerClassHops S K Γ f τ bs es k l with
      | none => simp [decision] at computed
      | some tail =>
        rw [decision] at computed
        change some (⟨mid,⟨q,r,.root .lower⟩⟩ :: tail) = some hops at computed
        cases computed
        obtain ⟨inRange,tailBound⟩ := ih tail next rLe decision
        have count : k+1-l = (k-l)+1 := by omega
        refine ⟨by omega,?_⟩
        rw [count,pathBound]
        change (pair (encodeClassHop ⟨mid,⟨q,r,.root .lower⟩⟩) (encodeClassPath tail) + 1) ≤ _
        exact Nat.add_le_add_right (pairLe (hopCodeLe cap mid q r midLe top rLe) tailBound) 1

theorem exact_LowerWitnessWithinFuel : LowerWitnessWithinFuel := by
  intro S K Γ f τ bs es first last hops closed before computed
  rw [exact_LowerWitnessFuelEvaluation]
  have bound := (bounded S K Γ f τ bs es first last (encodeTerm (.numbered f τ first bs es))
    hops closed before (Nat.le_refl _) computed).2
  exact Nat.lt_succ_of_le bound

#print axioms exact_LowerWitnessFuelEvaluation
#print axioms exact_LowerWitnessWithinFuel

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsLowerPathFuelProofV1
