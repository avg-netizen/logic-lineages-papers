module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSlotMultisetTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedScratchSwapProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralCountConsAgreementProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralCountEquivalenceProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof

/-! Frozen targets SHA-256 `431f0c3bf667b5835291f35249ec0544d163bd4f9cd3bb087a29062dcef6311d`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSlotMultisetProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchElim successorBranchElim)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalControlGraphSupportProof
  (compositionValue projectionValue programRename valueUnique)
open ID1Completion.InternalListCodec (consCode)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm trans)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeProof (optionGraphCases)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalLiteralCountConsAgreementProof (exact_LiteralConsCongruence)
open NumberedWindowInternalLiteralCountEquivalenceProof
  (exact_LiteralEquivalenceReflexive exact_LiteralObserverSymmetry)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename tripleInputsRename)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (childAddress slotAddress prependSlot)
open Paper16AccessibilityMilestoneWrappedJoinedScratchSwapProofV1 (exact_ScratchPermutationFromAdjacentCons)
open Paper16AccessibilityMilestoneWrappedJoinedSlotMultisetTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem slotValue (L : Program 3) (types : List Nat) (seed tail ctx address : OTerm α)
    (found : D B Γ (programGraph (childAddress L types) address ![ctx,seed])) :
    D B Γ (programGraph (slotAddress L types) address ![seed,tail,ctx]) := by
  let xs : Fin 3 → OTerm α := ![seed,tail,ctx]
  apply compositionValue (childAddress L types) ![.projection 2,.projection 0] address xs ![ctx,seed] found
  exact fun i => Fin.cases (projectionValue 2 xs)
    (Fin.cases (projectionValue 0 xs) (fun k => Fin.elim0 k)) i

private theorem omitted (L : Program 3) (types : List Nat) (seed ctx tail out : OTerm α)
    (empty : D B Γ (programGraph (childAddress L types) z ![ctx,seed]))
    (held : D B Γ (programGraph (prependSlot L types) out ![seed,tail,ctx])) :
    D B Γ (eqn out tail) := by
  let xs : Fin 3 → OTerm α := ![seed,tail,ctx]
  let P := slotAddress L types
  let next : Program 3 := .composition consCode ![P,.projection 1]
  have h := zeroBranchElim P (.projection 1) next out xs (slotValue L types seed tail ctx z empty) held
  exact valueUnique (.projection 1) out tail xs h (projectionValue 1 xs)

private theorem inserted (L : Program 3) (types : List Nat) (seed ctx tail out n : OTerm α)
    (positive : D B Γ (programGraph (childAddress L types) (suc n) ![ctx,seed]))
    (held : D B Γ (programGraph (prependSlot L types) out ![seed,tail,ctx])) :
    D B Γ (consGraph out (suc n) tail) := by
  let xs : Fin 3 → OTerm α := ![seed,tail,ctx]
  let P := slotAddress L types
  let next : Program 3 := .composition consCode ![P,.projection 1]
  have found := slotValue L types seed tail ctx (suc n) positive
  have h := successorBranchElim P (.projection 1) next out n xs found held
  apply compositionRecover consCode ![P,.projection 1] out xs
    (Fin.cons (suc n) (Fin.cons tail Fin.elim0)) h
  exact fun i => Fin.cases found (Fin.cases (projectionValue 1 xs) (fun k => Fin.elim0 k)) i

private theorem movePrep {β : Type} (P : Program 3) (seed tail ctx out : OTerm α)
    (j : α → β) (Δ : List (Formula β)) (keep : ∀ p ∈ Γ, p.relabel j ∈ Δ)
    (held : D B Γ (programGraph P out ![seed,tail,ctx])) :
    D B Δ (programGraph P (out.relabel j) ![seed.relabel j,tail.relabel j,ctx.relabel j]) := by
  simpa only [programRename,tripleInputsRename] using renameInto held j Δ keep

private theorem movePerm {β : Type} (x y : OTerm α) (j : α → β) (Δ : List (Formula β))
    (keep : ∀ p ∈ Γ, p.relabel j ∈ Δ) (held : D B Γ (programGraph permutation (suc z) ![x,y])) :
    D B Δ (programGraph permutation (suc z) ![x.relabel j,y.relabel j]) := by
  simpa only [programRename,binaryInputsRename,sucRelabel,zRelabel] using renameInto held j Δ keep

private theorem permuteEqual (a b x y : OTerm α) (aEq : D B Γ (eqn a x)) (bEq : D B Γ (eqn b y))
    (h : D B Γ (programGraph permutation (suc z) ![a,b])) :
    D B Γ (programGraph permutation (suc z) ![x,y]) :=
  inputsTransport permutation (suc z) ![a,b] ![x,y]
    (fun i => Fin.cases aEq (Fin.cases bEq (fun j => Fin.elim0 j)) i) h

theorem exact_PrependSlotPreservesPermutation : PrependSlotPreservesPermutation := by
  intro L types B α Γ seed ctx left right x y same runX runY
  let P := prependSlot L types
  apply optionGraphCases (childAddress L types) ![ctx,seed] _
  · intro β j Δ keep none
    rw [binaryInputsRename] at none
    simp only [programRename,binaryInputsRename,sucRelabel,zRelabel]
    let s := seed.relabel j
    let c := ctx.relabel j
    let a := left.relabel j
    let b := right.relabel j
    let u := x.relabel j
    let v := y.relabel j
    have eX := omitted L types s c a u none (movePrep P seed left ctx x j Δ keep runX)
    have eY := omitted L types s c b v none (movePrep P seed right ctx y j Δ keep runY)
    exact permuteEqual a b u v (eX.map symm) (eY.map symm) (movePerm left right j Δ keep same)
  · intro β j Δ n keep found
    rw [binaryInputsRename] at found
    simp only [programRename,binaryInputsRename,sucRelabel,zRelabel]
    let s := seed.relabel j
    let c := ctx.relabel j
    let a := left.relabel j
    let b := right.relabel j
    let u := x.relabel j
    let v := y.relabel j
    exact exact_LiteralConsCongruence (suc n) a b u v
      (inserted L types s c a u n found (movePrep P seed left ctx x j Δ keep runX))
      (inserted L types s c b v n found (movePrep P seed right ctx y j Δ keep runY))
      (movePerm left right j Δ keep same)

private theorem commuteWhenOmitted (L : Program 3) (types : List Nat) (a b ctx tail ta tb x y : OTerm α)
    (zero : D B Γ (programGraph (childAddress L types) z ![ctx,a]))
    (hA : D B Γ (programGraph (prependSlot L types) ta ![a,tail,ctx]))
    (hB : D B Γ (programGraph (prependSlot L types) tb ![b,tail,ctx]))
    (hX : D B Γ (programGraph (prependSlot L types) x ![a,tb,ctx]))
    (hY : D B Γ (programGraph (prependSlot L types) y ![b,ta,ctx])) :
    D B Γ (programGraph permutation (suc z) ![x,y]) := by
  let P := prependSlot L types
  have onlyTail := omitted L types a ctx tail ta zero hA
  have xEq := omitted L types a ctx tb x zero hX
  have yAtTail := inputsTransport P y ![b,ta,ctx] ![b,tail,ctx]
    (fun i => Fin.cases ⟨refl _⟩
      (Fin.cases onlyTail (Fin.cases ⟨refl _⟩ (fun k => Fin.elim0 k))) i) hY
  obtain ⟨first⟩ := xEq
  obtain ⟨last⟩ := valueUnique P tb y ![b,tail,ctx] hB yAtTail
  exact permuteEqual x x x y ⟨refl _⟩
    ⟨ID1Completion.InternalTagArithmeticSupportProof.trans first last⟩
    (exact_LiteralEquivalenceReflexive B α Γ x)

set_option maxHeartbeats 650000 in
theorem exact_TwoPrependSlotsCommuteUpToPermutation : TwoPrependSlotsCommuteUpToPermutation := by
  intro L types B α Γ a b ctx tail ta tb x y hA hB hX hY
  let P := prependSlot L types
  let F := childAddress L types
  apply optionGraphCases F ![ctx,a] _
  · intro β j Δ keep missing
    rw [binaryInputsRename] at missing
    simp only [programRename,binaryInputsRename,sucRelabel,zRelabel]
    exact commuteWhenOmitted L types (a.relabel j) (b.relabel j) (ctx.relabel j) (tail.relabel j)
      (ta.relabel j) (tb.relabel j) (x.relabel j) (y.relabel j) missing
      (movePrep P a tail ctx ta j Δ keep hA) (movePrep P b tail ctx tb j Δ keep hB)
      (movePrep P a tb ctx x j Δ keep hX) (movePrep P b ta ctx y j Δ keep hY)
  · intro β j Δ n keep found
    rw [binaryInputsRename] at found
    simp only [programRename,binaryInputsRename,sucRelabel,zRelabel]
    let a₀ := a.relabel j
    let b₀ := b.relabel j
    let c := ctx.relabel j
    let u := tail.relabel j
    let p := ta.relabel j
    let q := tb.relabel j
    let lhs := x.relabel j
    let rhs := y.relabel j
    have aStep := movePrep P a tail ctx ta j Δ keep hA
    have bStep := movePrep P b tail ctx tb j Δ keep hB
    have xStep := movePrep P a tb ctx x j Δ keep hX
    have yStep := movePrep P b ta ctx y j Δ keep hY
    apply optionGraphCases F ![c,b₀] _
    · intro γ k Θ stay missing
      rw [binaryInputsRename] at missing
      simp only [programRename,binaryInputsRename,sucRelabel,zRelabel]
      exact exact_LiteralObserverSymmetry (rhs.relabel k) (lhs.relabel k)
        (commuteWhenOmitted L types (b₀.relabel k) (a₀.relabel k) (c.relabel k) (u.relabel k)
          (q.relabel k) (p.relabel k) (rhs.relabel k) (lhs.relabel k) missing
          (movePrep P b₀ u c q k Θ stay bStep) (movePrep P a₀ u c p k Θ stay aStep)
          (movePrep P b₀ p c rhs k Θ stay yStep) (movePrep P a₀ q c lhs k Θ stay xStep))
    · intro γ k Θ m stay there
      rw [binaryInputsRename] at there
      simp only [programRename,binaryInputsRename,sucRelabel,zRelabel]
      have seen := renameInto found k Θ stay
      simp only [programRename,binaryInputsRename,sucRelabel] at seen
      exact exact_ScratchPermutationFromAdjacentCons B γ Θ (suc (n.relabel k)) (suc m) (u.relabel k)
        (p.relabel k) (q.relabel k) (lhs.relabel k) (rhs.relabel k)
        (inserted L types (a₀.relabel k) (c.relabel k) (u.relabel k) (p.relabel k) (n.relabel k)
          seen (movePrep P a₀ u c p k Θ stay aStep))
        (inserted L types (b₀.relabel k) (c.relabel k) (u.relabel k) (q.relabel k) m
          there (movePrep P b₀ u c q k Θ stay bStep))
        (inserted L types (a₀.relabel k) (c.relabel k) (q.relabel k) (lhs.relabel k) (n.relabel k)
          seen (movePrep P a₀ q c lhs k Θ stay xStep))
        (inserted L types (b₀.relabel k) (c.relabel k) (p.relabel k) (rhs.relabel k) m
          there (movePrep P b₀ p c rhs k Θ stay yStep))

#print axioms exact_PrependSlotPreservesPermutation
#print axioms exact_TwoPrependSlotsCommuteUpToPermutation

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSlotMultisetProofV1
