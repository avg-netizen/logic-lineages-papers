module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextFrameFuelTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextPackedFuelProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelCompareProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelRowsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalPairingOrderArithmeticProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof

/-! Frozen target 26c78ace3bb7deae9d11916e748d0e6a6da68b6d116a7da5a2256684574c7133. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextFrameFuelProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF orderRename)
open ID1Completion.InternalOriginalPairingOrderArithmeticProof (formulaCases)
open ID1Completion.InternalQuotientComparisonProof (equalToNext)
open ID1Completion.InternalSquareRootArithmeticSupportProof (rightSuccessor)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc sucRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open ID1Completion.InternalUnpairArithmeticProof (notLessWeak)
open ID1Completion.InternalUnpairReverseBoundsArithmeticProof (weakTrans)
open NumberedWindowInternalLiteralLambdaFrameProof (lambdaWitnessTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelCompareProofV1 (exact_OpenStatWrappedFuelCountWeak)
open Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelRowsProofV1
  (exact_OpenStatWrappedFuelStep wrappedFuelStepWeak)
open Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelTargetsV1 (wrappedFuelLoop)
open Paper16AccessibilityMilestoneSharedExchangeContextPackedFuelProofV1 (exact_OpenWrappedPackedFuel exact_OpenWrappedFuelFloor)
open Paper16AccessibilityMilestoneSharedExchangeContextPackedFuelTargetsV1 (successorCount witnessWraps)
open Paper16AccessibilityMilestoneSharedExchangeContextFrameFuelTargetsV1
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andL andR)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem maximumCases (a b : OTerm α) (goal : Formula α)
    (use : ∀ (Δ : List (Formula α)) (up : OTerm α),
      (∀ f ∈ Γ, f ∈ Δ) → (up = a ∨ up = b) →
      D B Δ (ltF a (suc up)) → D B Δ (ltF b (suc up)) → D B Δ goal) :
    D B Γ goal := by
  apply formulaCases (ltF a b) goal
  · exact use _ b (fun _ mem => List.mem_cons_of_mem _ mem) (Or.inr rfl)
      (rightSuccessor a b ⟨Derivation.hypothesis List.mem_cons_self⟩) ⟨equalToNext (refl b)⟩
  · exact use _ a (fun _ mem => List.mem_cons_of_mem _ mem) (Or.inl rfl)
      ⟨equalToNext (refl a)⟩ (notLessWeak a b ⟨Derivation.hypothesis List.mem_cons_self⟩)

private theorem weakenInto {Δ : List (Formula α)} {goal : Formula α}
    (keep : ∀ f ∈ Γ, f ∈ Δ) (held : D B Γ goal) : D B Δ goal :=
  held.map (Derivation.weakening keep)

private theorem successorCountRename {β : Type} (steps : Nat) (x : OTerm α) (j : α → β) :
    (successorCount steps x).relabel j = successorCount steps (x.relabel j) := by
  induction steps with
  | zero => rfl
  | succ steps ih => simp only [successorCount,sucRelabel,ih]

private theorem countBelow (steps : Nat) (n : OTerm α) :
    D B Γ (ltF n (suc (successorCount steps n))) := by
  induction steps with
  | zero => exact ⟨equalToNext (refl n)⟩
  | succ steps ih =>
    let s := successorCount steps n
    exact weakTrans n s (suc s) ih (rightSuccessor s (suc s) ⟨equalToNext (refl s)⟩)

theorem exact_OpenContextChildBudget : OpenContextChildBudget := by
  intro steps B α Γ first second third count cap goal firstGap secondGap thirdGap capBound use
  apply maximumCases first second goal
  intro Δ chosen keep fromPair firstLe secondLe
  have pairGap : D B Δ (ltF (successorCount steps chosen) (suc count)) := by
    obtain rfl | rfl := fromPair
    · exact weakenInto keep firstGap
    · exact weakenInto keep secondGap
  apply maximumCases chosen third goal
  intro Ω latest keep' fromAll pairLe thirdLe
  have carry : ∀ p ∈ Γ, p ∈ Ω := fun p mem => keep' _ (keep p mem)
  have gap : D B Ω (ltF (successorCount steps latest) (suc count)) := by
    obtain rfl | rfl := fromAll
    · exact weakenInto keep' pairGap
    · exact weakenInto carry thirdGap
  have exhausted : D B Ω (ltF latest (suc count)) :=
    weakTrans latest (successorCount steps latest) count (countBelow steps latest) gap
  have bound := weakTrans latest count cap exhausted (weakenInto carry capBound)
  have allF := weakTrans first chosen latest (weakenInto keep' firstLe) pairLe
  have allS := weakTrans second chosen latest (weakenInto keep' secondLe) pairLe
  apply programCases wrappedFuelLoop ![latest,cap] goal
  intro β j Θ out stay computed
  rw [binaryInputsRename] at computed
  have retape (x y : OTerm α) (cmp : D B Ω (ltF x (suc y))) :
      D B Θ (ltF (x.relabel j) (suc (y.relabel j))) := by
    have moved := renameInto cmp j Θ stay
    rwa [orderRename,sucRelabel] at moved
  have budget := retape (successorCount steps latest) count gap
  rw [successorCountRename] at budget
  exact use β j Θ (latest.relabel j) out (fun p mem => stay p (carry p mem))
    (retape first latest allF) (retape second latest allS) (retape third latest thirdLe)
    budget (retape latest cap bound) computed

theorem exact_OpenContextPackAtBudget : OpenContextPackAtBudget := by
  intro B α Γ fields tag small large cap low high start finish space tagBound fieldsBound
  have exactTag := weakTrans tag cap low tagBound (exact_OpenWrappedFuelFloor B α Γ small cap low start)
  have packed := exact_OpenWrappedPackedFuel B α Γ fields tag small cap low start exactTag fieldsBound
  have last := exact_OpenStatWrappedFuelCountWeak B α Γ (successorCount (fields.length+1) small)
    large cap (witnessWraps (fields.length+1) low) high space (andL packed) finish
  exact weakTrans _ _ _ (andR packed) last

theorem exact_OpenContextLambdaAtBudget : OpenContextLambdaAtBudget := by
  intro B α Γ cert small large cap low high start finish space child
  have next := exact_OpenStatWrappedFuelStep B α Γ small cap low start
  have budget := exact_OpenStatWrappedFuelCountWeak B α Γ (suc small) large cap
    (lambdaWitnessTerm low) high space next finish
  exact weakTrans _ _ _ (wrappedFuelStepWeak cert low child) budget

#print axioms exact_OpenContextChildBudget
#print axioms exact_OpenContextPackAtBudget
#print axioms exact_OpenContextLambdaAtBudget

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextFrameFuelProofV1
