module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsLowerPathTargetsV2
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticLeastClassChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowApplicationDomainProof
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowNumberedDomainProof
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowTypingBitsChecks

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsLowerPathProofV2

open NumberedWindowApplicationDomainProof (rootInWindow)
open NumberedWindowArithmeticLeastClass (finiteC leastCode)
open NumberedWindowArithmeticLeastClassChecks (exact_LeastCodeSpecification)
open NumberedWindowClassPathWitnessBits (ClassHop classEdgeBit classWalkBit positiveClassPathBit)
open NumberedWindowDomain (InWindow)
open NumberedWindowNumberedDomainProof (parts numbered)
open NumberedWindowRawWitnessBits (rawBit finiteWindowWitnessBit)
open NumberedWindowRawWitnessRootBits (rootBit)
open NumberedWindowSyntax (NTerm NArgs)
open NumberedWindowTypingBitsChecks (exact_FiniteWindowBit exact_LiteralTermEquality)
open Paper16AccessibilityMilestoneConstructorRuleRowsLowerPathTargetsV2

private theorem atLabel (S : Spine.Signature) (K Γ : List Ty) (f : Head) (τ : Ty)
    (bs es : NArgs) (src dst : Nat) (closed : DecisionSourceUniverse.Closed K)
    (before : InWindow S K (finiteC Γ) τ (.numbered f τ src bs es)) :
    InWindow S K (finiteC Γ) τ (.numbered f τ dst bs es) := by
  obtain ⟨base,extras,head,guardBase,guardExtras⟩ := parts before
  exact numbered base extras head (closed τ (rootInWindow before)) guardBase guardExtras

theorem exact_LowerClassWalk : LowerClassWalk := by
  intro S K Γ f τ bs es first last closed before bound
  induction first with
  | zero =>
    have equal := Nat.eq_zero_of_le_zero bound
    subst last
    obtain ⟨src,_,least,_⟩ :=
      exact_LeastCodeSpecification S K Γ τ (.numbered f τ 0 bs es) closed before
    exact ⟨src,src,[],least,least,by simp [lowerClassHops],rfl,by simp [classWalkBit]⟩
  | succ k ih =>
    obtain ⟨src,_,least,_⟩ :=
      exact_LeastCodeSpecification S K Γ τ (.numbered f τ (k+1) bs es) closed before
    by_cases equal : last = k+1
    · subst last
      exact ⟨src,src,[],least,least,by simp [lowerClassHops],by simp,by simp [classWalkBit]⟩
    · have prior : last ≤ k := by omega
      have next := atLabel S K Γ f τ bs es (k+1) k closed before
      obtain ⟨mid,dst,tail,midLeast,dstLeast,computed,length,tailValid⟩ := ih next prior
      let q := NTerm.numbered f τ (k+1) bs es
      let r := NTerm.numbered f τ k bs es
      let hop : ClassHop := ⟨mid,⟨q,r,.root .lower⟩⟩
      have oneStep : classEdgeBit S K Γ τ src mid hop.edge = true := by
        have qGood := (exact_FiniteWindowBit S K Γ τ q).mpr before
        have rGood := (exact_FiniteWindowBit S K Γ τ r).mpr next
        have raw : rawBit S K (.root .lower) q r = true := by
          change NumberedWindowLiteralEquality.termEq r r = true
          exact (exact_LiteralTermEquality r r).mpr rfl
        have qLeast : leastCode S K Γ τ q = some src := least
        have rLeast : leastCode S K Γ τ r = some mid := midLeast
        change classEdgeBit S K Γ τ src mid ⟨q,r,.root .lower⟩ = true
        unfold classEdgeBit finiteWindowWitnessBit
        rw [raw,qGood,rGood,qLeast,rLeast] <;> simp
      refine ⟨src,dst,hop::tail,least,dstLeast,?_,?_,?_⟩
      · simp only [lowerClassHops,if_neg equal,midLeast,computed,hop,q,r] <;> rfl
      · simp only [List.length_cons,length]
        omega
      · change (classEdgeBit S K Γ τ src mid hop.edge &&
          classWalkBit S K Γ τ mid tail dst) = true
        rw [oneStep,tailValid] <;> rfl

theorem exact_LowerClassPathCertificate : LowerClassPathCertificate := by
  intro S K Γ f τ bs es first last closed before smaller
  obtain ⟨src,dst,hops,srcLeast,dstLeast,chosen,length,walk⟩ :=
    exact_LowerClassWalk S K Γ f τ bs es first last closed before (Nat.le_of_lt smaller)
  refine ⟨src,dst,hops,srcLeast,dstLeast,chosen,?_⟩
  cases hops with
  | nil => simp at length; omega
  | cons current tail => exact walk

#print axioms exact_LowerClassWalk
#print axioms exact_LowerClassPathCertificate

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsLowerPathProofV2
