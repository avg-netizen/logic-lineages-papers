module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatFuelTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatFuelEvalProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatPathProofV1
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticLeastClassChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticFieldAlgorithmChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticTermCodeChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowTypingBitsChecks

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatFuelProofV1

open NumberedWindowArithmeticFields (encodeNode encodeFields)
open NumberedWindowArithmeticFieldAlgorithmChecks (exact_ExactTaggedNodeCodec)
open NumberedWindowArithmeticHeadCode (encodeHead)
open NumberedWindowArithmeticLeastClass (finiteC leastCode)
open NumberedWindowArithmeticLeastClassChecks (exact_LeastCodeSpecification)
open NumberedWindowArithmeticPathCode (encodeClassEdge encodeClassHop encodeClassPath)
open NumberedWindowArithmeticRawRootCode (encodeRoot)
open NumberedWindowArithmeticRawWitnessCode (encodeWitness)
open NumberedWindowArithmeticTermCode (encodeTerm encodeArgs)
open NumberedWindowArithmeticTermCodeChecks (exact_LiteralFieldBounds)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowArithmeticWitnessListCode (encodeListOf)
open NumberedWindowClassPathWitnessBits
open NumberedWindowDomain (InWindow)
open NumberedWindowFieldAlgorithm (packNode)
open NumberedWindowPairAlgorithm (pair)
open NumberedWindowRawWitnessBits (RawWitness finiteWindowWitnessBit)
open NumberedWindowRules (MarkDecrease)
open NumberedWindowSyntax (NTerm NArgs)
open NumberedWindowTypingBitsChecks (exact_FiniteWindowBit)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatFuelEvalProofV1 (exact_StatPathFuelEvaluation)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatFuelTargetsV1
open Paper16AccessibilityMilestoneConstructorRuleRowsStatPathProofV1 (exact_StatReplacementPath)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatPathTargetsV1

private theorem pairLe {a b c d : Nat} (h₁ : a ≤ c) (h₂ : b ≤ d) : pair a b ≤ pair c d := by
  have sum := Nat.add_le_add h₁ h₂
  exact Nat.add_le_add (Nat.mul_le_mul sum sum) h₁

private theorem fieldsLe {a b : List Nat} (hs : List.Forall₂ (· ≤ ·) a b) :
    encodeFields a ≤ encodeFields b := by
  induction hs with
  | nil => exact Nat.le_refl _
  | cons h _ ih => exact Nat.add_le_add_right (pairLe h ih) 1

private theorem nodeLe (tag : Nat) {a b : List Nat} (hs : List.Forall₂ (· ≤ ·) a b) :
    encodeNode tag a ≤ encodeNode tag b :=
  Nat.add_le_add_right (pairLe (Nat.le_refl _) (fieldsLe hs)) 1

private theorem labelLt (f : Head) (τ : Ty) (k : Nat) (bs es : NArgs) :
    k < encodeTerm (.numbered f τ k bs es) :=
  exact_LiteralFieldBounds.2.1 5 [encodeHead f,encodeTy τ,k,encodeArgs bs,encodeArgs es] k (by simp)

private theorem bodyLt (σ : Ty) (q : NTerm) : encodeTerm q < encodeTerm (.lam σ q) :=
  exact_LiteralFieldBounds.2.1 2 [encodeTy σ,encodeTerm q] (encodeTerm q) (by simp)

private theorem labelLe (f : Head) (τ : Ty) (bs es : NArgs) {k l : Nat} (h : k ≤ l) :
    encodeTerm (.numbered f τ k bs es) ≤ encodeTerm (.numbered f τ l bs es) :=
  nodeLe 5 (.cons (Nat.le_refl _) (.cons (Nat.le_refl _)
    (.cons h (.cons (Nat.le_refl _) (.cons (Nat.le_refl _) .nil)))))

private theorem lambdaLe (σ : Ty) {q r : NTerm} (h : encodeTerm q ≤ encodeTerm r) :
    encodeTerm (.lam σ q) ≤ encodeTerm (.lam σ r) :=
  nodeLe 2 (.cons (Nat.le_refl _) (.cons h .nil))

private theorem baseMarkLe (cap k : Nat) (within : k ≤ cap+1) :
    encodeWitness (.root (.mark k)) ≤ markBound cap :=
  nodeLe 0 (.cons (nodeLe 0 (.cons within .nil)) .nil)

private theorem baseLowerLe (cap : Nat) : encodeWitness (.root .lower) ≤ markBound cap := by
  have small : encodeWitness (.root .lower) ≤ encodeWitness (.root (.mark 1)) := by decide
  exact small.trans (baseMarkLe cap 1 (by omega))

private theorem wrappedMonotone (cap : Nat) : Monotone (wrappedBound cap) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [wrappedBound,← exact_ExactTaggedNodeCodec.1]
  exact (exact_LiteralFieldBounds.2.1 1 [wrappedBound cap i] (wrappedBound cap i) List.mem_cons_self).le

private theorem pathMonotone (hop : Nat) : Monotone (markPathBound hop) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [markPathBound]
  let tail := markPathBound hop n
  have square : tail ≤ pair 0 tail := by
    change tail ≤ (0+tail)*(0+tail)+0
    simpa only [Nat.zero_add,Nat.add_zero] using Nat.le_mul_self tail
  exact (square.trans (pairLe (Nat.zero_le hop) (Nat.le_refl tail))).trans (Nat.le_succ _)

private theorem finiteBounds (f : Head) (τ : Ty) (bs es : NArgs) (k l : Nat) :
    (lowerEdges f τ bs es k l).length ≤ k ∧
    ∀ e ∈ lowerEdges f τ bs es k l, encodeTerm e.source ≤ encodeTerm (.numbered f τ k bs es) ∧
      encodeTerm e.target ≤ encodeTerm (.numbered f τ k bs es) ∧ e.witness = .root .lower := by
  induction k with
  | zero => simp [lowerEdges]
  | succ k ih =>
    by_cases prior : l ≤ k
    · rw [lowerEdges,if_pos prior]
      refine ⟨Nat.succ_le_succ ih.1,?_⟩
      intro e found
      obtain rfl | present := List.mem_cons.mp found
      · exact ⟨Nat.le_refl _,labelLe f τ bs es (Nat.le_succ _),rfl⟩
      · obtain ⟨source,target,code⟩ := ih.2 e present
        exact ⟨source.trans (labelLe f τ bs es (Nat.le_succ _)),
          target.trans (labelLe f τ bs es (Nat.le_succ _)),code⟩
    · simp [lowerEdges,prior]

private theorem encodedEdges {q r : NTerm} (step : MarkDecrease q r) (cap : Nat)
    (first : encodeTerm q ≤ cap) (last : encodeTerm r ≤ cap) :
    (markEdges q r).length ≤ encodeTerm q+1 ∧
    ∀ e ∈ markEdges q r,
      encodeTerm e.source ≤ max (encodeTerm q) (encodeTerm r) ∧
      encodeTerm e.target ≤ max (encodeTerm q) (encodeTerm r) ∧
      encodeWitness e.witness ≤ wrappedBound cap (encodeTerm q) := by
  induction step with
  | @omega f bs k =>
    rw [markEdges]
    refine ⟨Nat.succ_le_succ (Nat.zero_le _),?_⟩
    intro e found
    have eq := List.mem_singleton.mp found
    subst e
    refine ⟨Nat.le_max_left _ _,Nat.le_max_right _ _,?_⟩
    have kLe := (labelLt f f.result k bs .nil).le.trans last
    apply (baseMarkLe cap k (kLe.trans (Nat.le_succ _))).trans
    exact wrappedMonotone cap (Nat.zero_le _)
  | @finite l k f τ bs es _ =>
    rw [markEdges]
    have fit := finiteBounds f τ bs es k l
    have bounds := labelLt f τ k bs es
    refine ⟨fit.1.trans (bounds.le.trans (Nat.le_succ _)),?_⟩
    intro e found
    obtain ⟨src,dst,which⟩ := fit.2 e found
    refine ⟨src.trans (Nat.le_max_left _ _),dst.trans (Nat.le_max_left _ _),?_⟩
    rw [which]
    exact (baseLowerLe cap).trans (wrappedMonotone cap (Nat.zero_le _))
  | @lam q r σ step ih =>
    obtain ⟨len,smaller⟩ := ih ((bodyLt σ q).le.trans first) ((bodyLt σ r).le.trans last)
    rw [markEdges,List.length_map]
    refine ⟨len.trans (Nat.succ_le_succ (bodyLt σ q).le),?_⟩
    intro e found
    obtain ⟨raw,present,rfl⟩ := List.mem_map.mp found
    obtain ⟨src,dst,code⟩ := smaller raw present
    have lift (u : NTerm) (hu : encodeTerm u ≤ max (encodeTerm q) (encodeTerm r)) :
        encodeTerm (.lam σ u) ≤ max (encodeTerm (.lam σ q)) (encodeTerm (.lam σ r)) := by
      rcases Nat.le_total (encodeTerm q) (encodeTerm r) with left | right
      · rw [max_eq_right left] at hu
        exact (lambdaLe σ hu).trans (Nat.le_max_right _ _)
      · rw [max_eq_left right] at hu
        exact (lambdaLe σ hu).trans (Nat.le_max_left _ _)
    refine ⟨lift _ src,lift _ dst,?_⟩
    apply Nat.le_trans _ (wrappedMonotone cap (Nat.succ_le_of_lt (bodyLt σ q)))
    change encodeNode 1 [encodeWitness raw.witness] ≤ packNode 1 [wrappedBound cap (encodeTerm q)]
    rw [← exact_ExactTaggedNodeCodec.1]
    exact nodeLe 1 (.cons code .nil)

private theorem addressedBound (S : Spine.Signature) (K Γ : List Ty) (τ : Ty)
    (closed : DecisionSourceUniverse.Closed K) (cap : Nat)
    (edges : List ClassEdgeWitness) (hops : List ClassHop) (src dst : Nat)
    (read : addressEdges S K Γ τ edges = some hops)
    (walk : classWalkBit S K Γ τ src hops dst = true)
    (bounds : ∀ e ∈ edges, encodeTerm e.source ≤ cap ∧ encodeTerm e.target ≤ cap ∧
      encodeWitness e.witness ≤ wrappedBound cap cap) :
    encodeClassPath hops ≤ markPathBound (markHopBound cap) edges.length := by
  induction edges generalizing hops src with
  | nil =>
    have same : some [] = some hops := read
    cases same
    exact Nat.le_refl _
  | cons e rest ih =>
    cases least : leastCode S K Γ τ e.target with
    | none => simp [addressEdges,least] at read
    | some next =>
      cases tail : addressEdges S K Γ τ rest with
      | none => simp [addressEdges,least,tail] at read
      | some following =>
        have shape : some (⟨next,e⟩::following) = some hops := by
          simpa [addressEdges,least,tail] using read
        cases shape
        have verified : classEdgeBit S K Γ τ src next e = true ∧
            classWalkBit S K Γ τ next following dst = true := by
          simpa only [classWalkBit,Bool.and_eq_true] using walk
        have finite : finiteWindowWitnessBit S K Γ τ e.witness e.source e.target = true := by
          have edge := verified.1
          simp only [classEdgeBit,Bool.and_eq_true] at edge
          exact edge.1.1
        have okTarget : InWindow S K (finiteC Γ) τ e.target := by
          simp only [finiteWindowWitnessBit,Bool.and_eq_true] at finite
          exact (exact_FiniteWindowBit S K Γ τ e.target).mp finite.2
        obtain ⟨srcBound,dstBound,wt⟩ := bounds e List.mem_cons_self
        obtain ⟨minimum,_,code,_,_,_,_,small,_⟩ :=
          exact_LeastCodeSpecification S K Γ τ e.target closed okTarget
        have eq : minimum = next := Option.some.inj (code.symm.trans least)
        have minBound : minimum ≤ cap := (small e.target (.refl okTarget.1)).trans dstBound
        have nextBound : next ≤ cap := eq ▸ minBound
        have hopBound : encodeClassHop ⟨next,e⟩ ≤ markHopBound cap := by
          simp only [encodeClassHop,encodeClassEdge,markHopBound,← exact_ExactTaggedNodeCodec.1]
          exact nodeLe 2 (.cons nextBound (.cons (nodeLe 1 (.cons srcBound (.cons dstBound (.cons wt .nil)))) .nil))
        have remBound := ih following next tail verified.2
          (fun x present => bounds x (List.mem_cons_of_mem _ present))
        change pair (encodeClassHop ⟨next,e⟩) (encodeClassPath following)+1 ≤
          pair (markHopBound cap) (markPathBound (markHopBound cap) rest.length)+1
        exact Nat.add_le_add_right (pairLe hopBound remBound) 1

theorem exact_StatPathWithinFuel : StatPathWithinFuel := by
  intro S K Γ τ q r cap hops closed before step qCap rCap recorded
  obtain ⟨source,target,built,_,_,known,_,positive⟩ :=
    exact_StatReplacementPath S K Γ τ q r closed before step
  have same : built = hops := Option.some.inj (known.symm.trans recorded)
  subst built
  simp only [positiveClassPathBit,Bool.and_eq_true] at positive
  obtain ⟨length,each⟩ := encodedEdges step cap qCap rCap
  have bound := addressedBound S K Γ τ closed cap (markEdges q r) hops source target recorded positive.2 (by
    intro e found
    obtain ⟨x,y,w⟩ := each e found
    have top := max_le qCap rCap
    exact ⟨x.trans top,y.trans top,w.trans (wrappedMonotone cap qCap)⟩)
  have all := bound.trans (pathMonotone (markHopBound cap) (length.trans (Nat.succ_le_succ qCap)))
  rw [exact_StatPathFuelEvaluation]
  exact Nat.lt_succ_of_le all

#print axioms exact_StatPathWithinFuel

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatFuelProofV1
