module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatWitnessFuelTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatCapProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatInsertionProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatDirectFuelProofV1
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowActualPairAlgorithmChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowApplicationDomainProof
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticFieldAlgorithmChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticLeastClassChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowConstructorRepresentationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementNumericFieldsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchProgramControlProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatWitnessFuelProofV1

open LogicLineages.ComputabilityKnowledge GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering
open NumberedWindowApplicationDomainProof (rootInWindow)
open NumberedWindowArithmeticBinderCode (encodeBinders)
open NumberedWindowArithmeticClassAddress (encodeAddress)
open NumberedWindowArithmeticDirectMultisetBits (DirectMultisetWitness InsertedOccurrence)
open NumberedWindowArithmeticFields (encodeFields encodeNode)
open NumberedWindowArithmeticFieldAlgorithmChecks (exact_ExactTaggedNodeCodec)
open NumberedWindowArithmeticLeastClass (finiteC leastCode)
open NumberedWindowArithmeticLeastClassChecks (exact_LeastCodeSpecification)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowArithmeticTermCode (encodeTerm)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowConstructorArgumentAddresses (slot)
open NumberedWindowConstructorRepresentationProof (ownerParts)
open NumberedWindowDomain (InWindow)
open NumberedWindowFieldAlgorithm (pack)
open NumberedWindowInternalAtomicRefinementNumericFieldsProof (literalFields)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeDispatchProgramControlProof (vectorOne vectorThree literalEvaluation)
open NumberedWindowInternalFreshProbeParsedEmitter (rawContext)
open NumberedWindowPairAlgorithm (pair)
open NumberedWindowPrimary (Primary)
open NumberedWindowSyntax (NTerm)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (atEndpoint)
open Paper16AccessibilityMilestoneConstructorCoordinatesProfileTargetsV1 (sourceAddress)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatCapProofV1 (exact_StatOwnerCapCorrect)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatCapTargetsV1 (statOwnerCap)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatDirectFuelProofV1 (exact_StatDirectWithinFuel)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatDirectFuelTargetsV1 (addressCap statDirectFuel)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatDirectTargetsV1 (statDirectWitness)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatInsertionProofV1 (exact_StatInsertionChoice)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatInsertionTargetsV1 (statInsertion)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatWitnessFuelTargetsV1

private theorem mapMOrigin {α β : Type} (f : α → Option β) (xs : List α) (ys : List β)
    (computed : xs.mapM f = some ys) :
    ys.length = xs.length ∧ ∀ y ∈ ys, ∃ x ∈ xs, f x = some y := by
  induction xs generalizing ys with
  | nil =>
    have done : ([] : List β) = ys := Option.some.inj computed
    subst ys
    exact ⟨rfl,fun _ h => nomatch h⟩
  | cons a tail ih =>
    cases first : f a with
    | none => simp [List.mapM_cons,first] at computed
    | some b =>
      cases rest : tail.mapM f with
      | none => simp [List.mapM_cons,first,rest] at computed
      | some bs =>
        have done : b :: bs = ys := Option.some.inj (by simpa [List.mapM_cons,first,rest] using computed)
        subst ys
        obtain ⟨len,members⟩ := ih bs rest
        refine ⟨congrArg (·+1) len,?_⟩
        intro y found
        rcases List.mem_cons.mp found with rfl | present
        · exact ⟨a,List.mem_cons_self,first⟩
        · obtain ⟨x,hx,e⟩ := members y present
          exact ⟨x,List.mem_cons_of_mem _ hx,e⟩

private theorem typeBound {K : List Ty} {τ : Ty} (seen : τ ∈ K) : encodeTy τ ≤ statTypeCap K := by
  induction K with
  | nil => nomatch seen
  | cons σ tail ih =>
    change encodeTy τ ≤ encodeTy σ + statTypeCap tail
    rcases List.mem_cons.mp seen with rfl | present
    · exact Nat.le_add_right _ _
    · exact (ih present).trans (Nat.le_add_left _ _)

private theorem binderPack (Γ : List Ty) : pack (Γ.map encodeTy) = encodeBinders Γ := by
  induction Γ with
  | nil => rfl
  | cons σ tail ih => simp [pack,encodeBinders,ih,NumberedWindowActualPairAlgorithmChecks.currentPair]

private theorem pairLe {x y u v : Nat} (hx : x ≤ u) (hy : y ≤ v) : pair x y ≤ pair u v := by
  have sum := Nat.add_le_add hx hy
  exact Nat.add_le_add (Nat.mul_le_mul sum sum) hx

private theorem fieldsLe {a b : List Nat} (hs : List.Forall₂ (· ≤ ·) a b) :
    encodeFields a ≤ encodeFields b := by
  induction hs with
  | nil => exact Nat.le_refl _
  | cons h _ ih => exact Nat.add_le_add_right (pairLe h ih) 1

private theorem slotWithin {S K Γ} (closed : DecisionSourceUniverse.Closed K) (q : NTerm)
    (typed : InWindow S K (finiteC Γ) q.type q) (cap a : Nat)
    (raw : encodeTerm q ≤ cap) (read : slot S K Γ q = some a) :
    a ≤ addressCap cap (pack (Γ.map encodeTy)) (statTypeCap K) := by
  obtain ⟨least,b,h⟩ := Option.map_eq_some_iff.mp read
  obtain ⟨actual,_,code,_,_,_,_,minimum,_⟩ :=
    exact_LeastCodeSpecification S K Γ q.type q closed typed
  have same : actual = least := Option.some.inj (code.symm.trans b)
  have upper : least ≤ cap := same ▸ ((minimum q (Primary.refl typed.1)).trans raw)
  rw [← h,encodeAddress,addressCap,← exact_ExactTaggedNodeCodec.1,binderPack]
  exact Nat.add_le_add_right
    (pairLe (Nat.le_refl 3) (fieldsLe (.cons (Nat.le_refl _) (.cons (typeBound (rootInWindow typed))
      (.cons upper .nil))))) 1

private theorem reads {S K Γ} (part : NumberedWindowPrimitiveWitnessBits.ReplacementWitness)
    (w : DirectMultisetWitness) (value : statDirectWitness S K Γ part = some w) :
    part.kept.mapM (slot S K Γ) = some w.kept ∧ part.removed.mapM (slot S K Γ) = some w.removed ∧
      part.added.mapM (statInsertion S K Γ part.removed) = some w.inserted := by
  cases a : part.kept.mapM (slot S K Γ) with
  | none => simp [statDirectWitness,a] at value
  | some keep =>
    cases b : part.removed.mapM (slot S K Γ) with
    | none => simp [statDirectWitness,a,b] at value
    | some rem =>
      cases c : part.added.mapM (statInsertion S K Γ part.removed) with
      | none => simp [statDirectWitness,a,b,c] at value
      | some ins =>
        have e : (⟨keep,rem,ins⟩ : DirectMultisetWitness) = w :=
          Option.some.inj (by simpa [statDirectWitness,a,b,c] using value)
        subst w
        exact ⟨rfl,rfl,rfl⟩

theorem exact_StatWitnessFuel : StatWitnessFuel := by
  intro S K Γ C f g k bs es out x y part w s source target
    closed cover before after xFit yFit primaryX primaryY partition selected
  let cx := pack (Γ.map encodeTy)
  let tape := sourceAddress Γ g.result y ::ᵥ sourceAddress Γ g.result x ::ᵥ nil
  let cap := evaluate (statOwnerCap C s) tape
  have contextValue : evaluate (atEndpoint rawContext 1) tape = cx := by
    rw [atEndpoint,evaluate,vectorOne]
    exact (literalFields cx (encodeTy g.result) (encodeTerm x)).1
  have tyValue : evaluate (literal 2 (statTypeCap K)) tape = statTypeCap K :=
    literalEvaluation _ _ tape
  have fuel : evaluate (statPairFuel C s K) tape =
      evaluate statDirectFuel (cap ::ᵥ cx ::ᵥ statTypeCap K ::ᵥ nil) := by
    rw [statPairFuel,evaluate,vectorThree]
    change evaluate statDirectFuel
      (cap ::ᵥ evaluate (atEndpoint rawContext 1) tape ::ᵥ evaluate (literal 2 (statTypeCap K)) tape ::ᵥ nil) = _
    rw [contextValue,tyValue]
  rw [fuel]
  obtain ⟨remLen,addLen,keepLen,remRaw,addRaw,keepRaw⟩ :=
    exact_StatOwnerCapCorrect S K Γ C f g k bs es out x y part closed cover xFit yFit primaryX primaryY partition
  have oldTyped := (ownerParts (.numbered f g.result (k+1) bs es) before).2.1
  have newTyped := (ownerParts (.ordinary g out) after).2.1
  have keepFit : ∀ a ∈ part.kept, InWindow S K (finiteC Γ) a.type a :=
    fun a seen => oldTyped a (partition.1.mem_iff.mpr (List.mem_append_left _ seen))
  have remFit : ∀ b ∈ part.removed, InWindow S K (finiteC Γ) b.type b :=
    fun b seen => oldTyped b (partition.1.mem_iff.mpr (List.mem_append_right _ seen))
  have addFit : ∀ a ∈ part.added, InWindow S K (finiteC Γ) a.type a :=
    fun a seen => newTyped a (partition.2.1.mem_iff.mpr (List.mem_append_right _ seen))
  obtain ⟨kept,removed,inserted⟩ := reads part w selected
  obtain ⟨keptLen,keptSource⟩ := mapMOrigin _ _ _ kept
  obtain ⟨removedLen,removedSource⟩ := mapMOrigin _ _ _ removed
  obtain ⟨insertedLen,insertedSource⟩ := mapMOrigin _ _ _ inserted
  apply exact_StatDirectWithinFuel cap cx (statTypeCap K) w
    (keptLen.trans_le keepLen) (removedLen.trans_le remLen) (insertedLen.trans_le addLen)
  · intro a seen
    obtain ⟨q,present,e⟩ := keptSource a seen
    exact slotWithin closed q (keepFit q present) cap a (keepRaw q present) e
  · intro a seen
    obtain ⟨q,present,e⟩ := removedSource a seen
    exact slotWithin closed q (remFit q present) cap a (remRaw q present) e
  · intro e seen
    obtain ⟨a,present,exactEntry⟩ := insertedSource e seen
    obtain ⟨row,b,entry,oldMem,oldSlot,newSlot,_,path⟩ :=
      exact_StatInsertionChoice S K Γ part.removed a cap closed remFit remRaw (addRaw a present)
        (partition.2.2.2 a present)
    have same : row = e := Option.some.inj (entry.symm.trans exactEntry)
    subst row
    exact ⟨slotWithin closed a (addFit a present) cap e.target (addRaw a present) newSlot,
      slotWithin closed b (remFit b oldMem) cap e.dominator (remRaw b oldMem) oldSlot,path⟩

#print axioms exact_StatWitnessFuel

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatWitnessFuelProofV1
