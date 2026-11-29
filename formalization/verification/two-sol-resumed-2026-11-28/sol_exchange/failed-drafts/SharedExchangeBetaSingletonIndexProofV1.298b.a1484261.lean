module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaSingletonIndexTargetsV2
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAdditionCancellationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalBetaTotalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalFiniteBlocksSubstitutionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalOrderProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalQuotientComparisonProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionClosureLogicProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaSingletonIndexProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalAdditionCancellationProof (commutativity)
open ID1Completion.InternalAdditionLawsProof (add associativity leftSuccessor congAddLeft)
open ID1Completion.InternalBetaTotalityProof (addHyp)
open ID1Completion.InternalFiniteBlocksSubstitutionProof (renameIdentity)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderProof
  (actualOriginalOrderIntroduction orderCases renameInto congAddRight)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF orderRename addRelabel)
open ID1Completion.InternalPositiveUnfoldingSupportProof (weakenClosed)
open ID1Completion.InternalQuotientComparisonProof (actualOriginalComparison compareView)
open ID1Completion.InternalRecursionClosureLogicProof (disjunctionElimination)
open ID1Completion.InternalSourceInversionSupportProof (onEquality)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm trans congSuc cancelSuc addSucc)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc eqnRelabel sucRelabel)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneSharedExchangeBetaSingletonIndexTargetsV2

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem hypothesis (p : Formula α) : D B (p :: Γ) p :=
  ⟨Derivation.hypothesis List.mem_cons_self⟩

private theorem keep (p : Formula α) {q : Formula α} (held : D B Γ q) : D B (p :: Γ) q :=
  held.map (fun d => addHyp d p)

private theorem splitIndex (i j : OTerm α) (goal : Formula α)
    (left : D B (ltF i j :: Γ) goal) (same : D B (eqn i j :: Γ) goal) (right : D B (ltF j i :: Γ) goal) :
    D B Γ goal := by
  obtain ⟨a⟩ := left
  obtain ⟨b⟩ := same
  obtain ⟨c⟩ := right
  obtain ⟨ord⟩ := actualOriginalComparison B α i j
  let rest := eqn i j ⊔ ltF j i
  have tails : Derivation B Γ (rest.imp goal) :=
    Derivation.implicationIntroduction
      (disjunctionElimination (Derivation.hypothesis List.mem_cons_self)
        (addHyp (Derivation.implicationIntroduction b) rest) (addHyp (Derivation.implicationIntroduction c) rest))
  exact ⟨disjunctionElimination (compareView (weakenClosed ord Γ)) (Derivation.implicationIntroduction a) tails⟩

private theorem introLess (a b gap : OTerm α) (eq : Derivation B Γ (eqn (add a (suc gap)) b)) :
    D B Γ (ltF a b) := by
  apply actualOriginalOrderIntroduction B α Γ a b gap
  rw [onEquality]
  exact ⟨eq⟩

private theorem beforeOffset (i binder offset : OTerm α) (smaller : D B Γ (ltF i binder)) :
    D B Γ (ltF i (add offset binder)) := by
  refine orderCases Γ i binder (ltF i (add offset binder)) smaller ?_
  intro β j Δ gap _ ⟨paid⟩
  simp only [orderRename,addRelabel]
  let a := i.relabel j
  let b := binder.relabel j
  let d := offset.relabel j
  exact introLess a (add d b) (add gap d)
    (trans (congAddLeft a (symm (leftSuccessor gap d)))
      (trans (symm (associativity a (suc gap) d)) (trans (congAddRight d paid) (commutativity b d))))

private theorem beforeNext (a b : OTerm α) (smaller : D B Γ (ltF a b)) :
    D B Γ (ltF a (suc b)) := by
  refine orderCases Γ a b (ltF a (suc b)) smaller ?_
  intro β j Δ gap _ ⟨paid⟩
  simp only [orderRename,sucRelabel]
  exact introLess (a.relabel j) (suc (b.relabel j)) (suc gap)
    (trans (addSucc (a.relabel j) (suc gap)) (congSuc paid))

private theorem predBefore (i pred stop : OTerm α) (shape : D B Γ (eqn i (suc pred)))
    (smaller : D B Γ (ltF i (suc stop))) : D B Γ (ltF pred stop) := by
  refine orderCases Γ i (suc stop) (ltF pred stop) smaller ?_
  intro β j Δ gap stay ⟨paid⟩
  have same : D B Δ (eqn (i.relabel j) (suc (pred.relabel j))) := by
    simpa only [eqnRelabel,sucRelabel] using renameInto shape j Δ stay
  obtain ⟨eq⟩ := same
  let p := pred.relabel j
  let q := stop.relabel j
  rw [orderRename]
  exact introLess p q gap (cancelSuc
    (trans (symm (leftSuccessor p (suc gap))) (trans (symm (congAddRight (suc gap) eq)) (by
      simpa only [sucRelabel] using paid))))

private theorem binderBefore (offset binder : OTerm α) : D B Γ (ltF binder (suc (add offset binder))) :=
  introLess binder (suc (add offset binder)) offset
    (trans (addSucc binder offset) (congSuc (commutativity binder offset)))

private theorem beforeOffsetPlus (offset binder gap : OTerm α) :
    D B Γ (ltF binder (suc (add (add offset binder) gap))) :=
  introLess binder (suc (add (add offset binder) gap)) (add offset gap)
    (trans (addSucc binder (add offset gap))
      (congSuc (trans (symm (associativity binder offset gap)) (congAddRight gap (commutativity binder offset)))))

private theorem atIdentity (offset binder index : OTerm α) (goal : Formula α) (Δ : List (Formula α))
    (reach : ∀ p ∈ Γ, p ∈ Δ) (region : SingletonIndexRegion B Δ offset binder index)
    (use : ∀ (β : Type) (j : α → β) (Ξ : List (Formula β)), (∀ p ∈ Γ, p.relabel j ∈ Ξ) →
      SingletonIndexRegion B Ξ (offset.relabel j) (binder.relabel j) (index.relabel j) →
      D B Ξ (goal.relabel j)) : D B Δ goal := by
  simpa only [renameIdentity] using use α id Δ
    (by simpa only [renameIdentity] using reach)
    (by simpa only [Term.relabel_id] using region)

set_option maxHeartbeats 350000 in
theorem exact_OpenSingletonIndexRegion : OpenSingletonIndexRegion := by
  intro B α Γ offset binder index goal use
  let lower := add offset binder
  let upper := suc lower
  apply splitIndex index binder goal
  · let Δ := ltF index binder :: Γ
    have small : D B Δ (ltF index binder) := hypothesis _
    have below := beforeOffset index binder offset small
    exact atIdentity offset binder index goal Δ (fun p h => List.mem_cons_of_mem _ h)
      (.earlier small below (beforeNext index lower below)) use
  · let Δ := eqn index binder :: Γ
    exact atIdentity offset binder index goal Δ (fun p h => List.mem_cons_of_mem _ h)
      (.binderHit (hypothesis _)) use
  · let lowerHyp := ltF binder index
    let Γ' := lowerHyp :: Γ
    apply splitIndex index upper goal
    · let upperHyp := ltF index upper
      let Δ := upperHyp :: Γ'
      have lowerBound : D B Δ (ltF binder index) := keep upperHyp (hypothesis lowerHyp)
      have upperBound : D B Δ (ltF index upper) := hypothesis _
      refine orderCases Δ binder index goal lowerBound ?_
      intro β j Ξ gap stay ⟨paid⟩
      let d := binder.relabel j
      let x := index.relabel j
      let o := offset.relabel j
      let p := add d gap
      have ltLower : D B Ξ (ltF d x) := by
        simpa only [orderRename] using renameInto lowerBound j Ξ stay
      have ltUpper : D B Ξ (ltF x (suc (add o d))) := by
        simpa only [upper,lower,orderRename,sucRelabel,addRelabel,o,d,x] using renameInto upperBound j Ξ stay
      have eq : D B Ξ (eqn x (suc p)) := ⟨trans (symm paid) (addSucc d gap)⟩
      exact use β j Ξ (fun φ mem => stay φ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem)))
        (.between p ltLower eq (predBefore x p (add o d) eq ltUpper) ltUpper)
    · let Δ := eqn index upper :: Γ'
      exact atIdentity offset binder index goal Δ
        (fun p h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
        (.outerHit (hypothesis _) (binderBefore offset binder)) use
    · let upperHyp := ltF upper index
      let Δ := upperHyp :: Γ'
      have lowerBound : D B Δ (ltF binder index) := keep upperHyp (hypothesis lowerHyp)
      have upperBound : D B Δ (ltF upper index) := hypothesis _
      refine orderCases Δ upper index goal upperBound ?_
      intro β j Ξ gap stay ⟨paid⟩
      let d := binder.relabel j
      let x := index.relabel j
      let o := offset.relabel j
      let low := add o d
      let prev := add low gap
      let pred := suc prev
      have actual : Derivation B Ξ (eqn (add (suc low) (suc gap)) x) := by
        simpa only [upper,lower,sucRelabel,addRelabel,d,x,o,low] using paid
      have predEq : D B Ξ (eqn x (suc pred)) :=
        ⟨trans (symm actual) (trans (leftSuccessor low (suc gap)) (congSuc (addSucc low gap)))⟩
      have ltLower : D B Ξ (ltF d x) := by
        simpa only [orderRename] using renameInto lowerBound j Ξ stay
      have ltUpper : D B Ξ (ltF (suc low) x) := by
        simpa only [upper,lower,orderRename,sucRelabel,addRelabel,o,d,x,low] using renameInto upperBound j Ξ stay
      exact use β j Ξ (fun φ mem => stay φ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem)))
        (.later pred prev ltLower ltUpper predEq ⟨refl _⟩
          (introLess low pred gap (addSucc low gap)) (beforeOffsetPlus o d gap))

#print axioms exact_OpenSingletonIndexRegion

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaSingletonIndexProofV1
