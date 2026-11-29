module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatPathTargetsV1
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticLeastClassChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowMarkPathFiniteProof
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowPreservationChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowRawWitnessChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowTypingBitsChecks

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatPathProofV1

open NumberedWindowArithmeticLeastClass (finiteC leastCode)
open NumberedWindowArithmeticLeastClassChecks (exact_LeastCodeSpecification)
open NumberedWindowClassPathWitnessBits
open NumberedWindowDomain (InWindow Typed)
open NumberedWindowMarkPathFiniteProof (typedAtLabel)
open NumberedWindowPreservationChecks (exact_RawTypedAdmissibility)
open NumberedWindowRawWitnessBits (RawWitness rawBit finiteWindowWitnessBit)
open NumberedWindowRawWitnessChecks (exact_SuppliedRawWitnessSound)
open NumberedWindowRawWitnessRootBits (rootBit)
open NumberedWindowRules (MarkDecrease)
open NumberedWindowSyntax (NTerm NArgs)
open NumberedWindowTypingBitsChecks (exact_FiniteWindowBit exact_LiteralTermEquality)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatPathTargetsV1

private inductive TypedMarkWalk (S : Spine.Signature) (K : List Ty) (C : Spine.BoundContext) (τ : Ty) :
    NTerm → NTerm → List ClassEdgeWitness → Prop
  | done (q : NTerm) : TypedMarkWalk S K C τ q q []
  | push {q r t : NTerm} {w : RawWitness} {edges : List ClassEdgeWitness} :
      Typed C r τ → rawBit S K w q r = true → TypedMarkWalk S K C τ r t edges →
      TypedMarkWalk S K C τ q t (⟨q,r,w⟩::edges)

private theorem liftWalk {S K C σ τ q r edges}
    (path : TypedMarkWalk S K (C.push σ) τ q r edges) :
    TypedMarkWalk S K C (.arrow σ τ) (.lam σ q) (.lam σ r) (edges.map (lambdaEdge σ)) := by
  induction path with
  | done q => exact .done _
  | @push q r t w edges typed checked tail ih =>
    change TypedMarkWalk S K C (.arrow σ τ) (.lam σ q) (.lam σ t)
      (⟨.lam σ q,.lam σ r,.lam w⟩ :: edges.map (lambdaEdge σ))
    exact .push (.lam typed) (by simpa [rawBit] using checked) ih

private theorem lowerWalk (S : Spine.Signature) (K : List Ty) (C : Spine.BoundContext)
    (f : Head) (τ : Ty) (bs es : NArgs) (k l : Nat) (bound : l ≤ k)
    (typed : ∀ j, Typed C (.numbered f τ j bs es) τ) :
    TypedMarkWalk S K C τ (.numbered f τ k bs es) (.numbered f τ l bs es) (lowerEdges f τ bs es k l) ∧
      (lowerEdges f τ bs es k l).length = k-l := by
  induction k with
  | zero =>
    have equal := Nat.eq_zero_of_le_zero bound
    subst l
    exact ⟨.done _,rfl⟩
  | succ k ih =>
    by_cases prior : l ≤ k
    · obtain ⟨tail,length⟩ := ih prior
      rw [lowerEdges,if_pos prior]
      have check : rawBit S K (.root .lower)
          (.numbered f τ (k+1) bs es) (.numbered f τ k bs es) = true :=
        (exact_LiteralTermEquality (.numbered f τ k bs es) (.numbered f τ k bs es)).mpr rfl
      exact ⟨.push (typed k) check tail,by simp only [List.length_cons,length]; omega⟩
    · have equal : l = k+1 := by omega
      subst l
      rw [lowerEdges,if_neg prior]
      exact ⟨.done _,by simp⟩

private theorem checkedMarkEdges {S K q r} (step : MarkDecrease q r) :
    ∀ (C : Spine.BoundContext) (τ : Ty), Typed C q τ →
      TypedMarkWalk S K C τ q r (markEdges q r) ∧ 0 < (markEdges q r).length := by
  induction step with
  | omega =>
    intro C τ typed
    cases typed with
    | ordinary head =>
      rw [markEdges]
      refine ⟨.push (.numbered head .nil) ?_ (.done _),Nat.zero_lt_succ _⟩
      apply (exact_LiteralTermEquality _ _).mpr rfl
  | finite smaller =>
    intro C τ typed
    cases typed with
    | numbered base extra =>
      obtain ⟨path,length⟩ := lowerWalk S K C _ _ _ _ _ _ (Nat.le_of_lt smaller)
        (typedAtLabel (k := 0) (.numbered base extra))
      exact ⟨by simpa only [markEdges] using path,by simp only [markEdges,length]; omega⟩
  | lam step ih =>
    intro C τ typed
    cases typed with
    | lam body =>
      obtain ⟨path,length⟩ := ih _ _ body
      rw [markEdges,List.length_map]
      exact ⟨liftWalk path,length⟩

private theorem checkedAddressEdges {S K Γ τ q r edges}
    (closed : DecisionSourceUniverse.Closed K)
    (walk : TypedMarkWalk S K (finiteC Γ) τ q r edges) (before : InWindow S K (finiteC Γ) τ q) :
    ∃ source target hops,
      leastCode S K Γ τ q = some source ∧ leastCode S K Γ τ r = some target ∧
      addressEdges S K Γ τ edges = some hops ∧ hops.length = edges.length ∧
      classWalkBit S K Γ τ source hops target = true := by
  induction walk with
  | done q =>
    obtain ⟨code,_,least,_⟩ := exact_LeastCodeSpecification S K Γ τ q closed before
    exact ⟨code,code,[],least,least,rfl,rfl,by simp [classWalkBit]⟩
  | @push q r t witness tail typed checked _ ih =>
    have raw := exact_SuppliedRawWitnessSound.1 S K witness q r checked
    have admitted := exact_RawTypedAdmissibility S K (finiteC Γ) τ q r closed before typed raw
    obtain ⟨source,_,here,_⟩ := exact_LeastCodeSpecification S K Γ τ q closed before
    obtain ⟨next,target,hops,there,finish,assembled,length,run⟩ := ih admitted
    let e : ClassEdgeWitness := ⟨q,r,witness⟩
    have accepted : classEdgeBit S K Γ τ source next e = true := by
      have validQ := (exact_FiniteWindowBit S K Γ τ q).mpr before
      have validR := (exact_FiniteWindowBit S K Γ τ r).mpr admitted
      simp [e,classEdgeBit,finiteWindowWitnessBit,checked,validQ,validR,here,there]
    refine ⟨source,target,⟨next,e⟩::hops,here,finish,?_,?_,?_⟩
    · simp only [addressEdges,e,there,assembled] <;> rfl
    · simpa only [List.length_cons] using congrArg Nat.succ length
    · change (classEdgeBit S K Γ τ source next e && classWalkBit S K Γ τ next hops target) = true
      rw [accepted,run] <;> rfl

theorem exact_StatReplacementPath : StatReplacementPath := by
  intro S K Γ τ q r closed before lower
  obtain ⟨path,more⟩ := checkedMarkEdges (S := S) (K := K) lower (finiteC Γ) τ before.1
  obtain ⟨source,target,hops,here,there,built,length,run⟩ := checkedAddressEdges closed path before
  refine ⟨source,target,hops,here,there,built,length,?_⟩
  cases hops with
  | nil => simp at length; omega
  | cons first rest => exact run

#print axioms exact_StatReplacementPath

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatPathProofV1
