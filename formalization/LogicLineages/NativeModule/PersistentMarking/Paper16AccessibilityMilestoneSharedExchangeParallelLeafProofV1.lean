module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeParallelRelationTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeBooleanProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeListPartsProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalBetaTotalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphChoiceProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestCompositionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.SourceComputabilityCompletion.OriginalVariableDecoderEqualityProof

/-! Frozen target SHA-256 `77a4097da284c296c35367471bd6e7d6115ecb5852735fec1e2a0f9dd4662fe0`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeParallelLeafProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch constantZero conjunction)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchIntro zeroBranchElim successorBranchIntro)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue conjunctionAccept)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalBetaTotalityProof (addHyp disjunctionElimination)
open ID1Completion.InternalControlGraphChoiceProof (excludedMiddle)
open ID1Completion.InternalControlGraphSupportProof (projectionValue compositionValue)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalEqualityTestCompositionProof (equalityOfEqual)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalLessThanSupportProof (oneConstantValue)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn z suc)
open ID1Completion.SourceComputabilityCompletion.OriginalVariableDecoderEqualityProof (equalityReject)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalAuxExchangeMemoStepTargets (binaryAfter)
open Paper16AccessibilityMilestoneSharedExchangeHeterogeneousBoundTargetsV1 (ContainsRawBothWays)
open Paper16AccessibilityMilestoneSharedExchangeHeterogeneousMatrixTargetsV1 (imageRelation)
open Paper16AccessibilityMilestoneSharedExchangeParallelRelationTargetsV2
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeBooleanProofV1 (exact_ExchangeConjunctionReject)
open Paper16AccessibilityMilestoneStructuralStackExchangeLambdaImageTargetsV1 (rawExchangeImage)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem weaken {φ : Formula α} (h : D B Γ φ) (p : Formula α) : D B (p :: Γ) φ :=
  h.map (fun d => addHyp d p)

private theorem swapped (X : Program 2) (a b : OTerm α)
    (h : G B Γ X (suc z) ![b,a]) :
    G B Γ (reverseRaw X) (suc z) ![a,b] :=
  compositionValue X ![.projection 1,.projection 0] (suc z) ![a,b] ![b,a] h
    (fun j => Fin.cases (projectionValue 1 ![a,b])
      (Fin.cases (projectionValue 0 ![a,b]) (fun k => Fin.elim0 k)) j)

theorem exact_OpenParallelLeaf : OpenParallelLeaf := by
  intro X flag B α Γ a b reportedZero reportedOne
  let tape : Fin 2 → OTerm α := ![a,b]
  let Y := if flag then conjunction X (reverseRaw X) else constantZero 2
  let equal := eqn a b
  have positive (Δ : List (Formula α)) (same : D B Δ equal) : G B Δ (parallelLeaf X flag) (suc z) tape :=
    successorBranchIntro equalityTest Y (constantOne 2) (suc z) z tape
      (equalityOfEqual a b same) (oneConstantValue tape)
  refine ⟨positive Γ,?_,?_⟩
  · intro h direct back
    subst flag
    let P := eqn a b
    obtain ⟨yes⟩ := positive (P :: Γ) ⟨.hypothesis List.mem_cons_self⟩
    have both := conjunctionAccept X (reverseRaw X) tape (weaken direct P.not) (swapped X a b (weaken back P.not))
    obtain ⟨no⟩ := zeroBranchIntro equalityTest (conjunction X (reverseRaw X)) (constantOne 2)
      (suc z) tape (equalityReject a b ⟨.hypothesis List.mem_cons_self⟩) both
    exact ⟨disjunctionElimination (excludedMiddle P) (.implicationIntroduction yes) (.implicationIntroduction no)⟩
  · intro absent
    let P := eqn a b
    have yes : G B (P :: Γ) (parallelLeaf X flag) z tape := by
      obtain ⟨good⟩ := positive (P :: Γ) ⟨.hypothesis List.mem_cons_self⟩
      obtain ⟨bad⟩ := weaken absent P
      exact ⟨.explosion (.implicationElimination bad good)⟩
    let Δ := P.not :: Γ
    have noEq : G B Δ equalityTest z tape := equalityReject a b ⟨.hypothesis List.mem_cons_self⟩
    have off : G B Δ Y z tape := by
      cases flag
      · exact constantZeroValue tape
      · apply exact_ExchangeConjunctionReject 2 X (reverseRaw X) B α Δ tape
        let test := programGraph (conjunction X (reverseRaw X)) (suc z) tape
        have bad : D B (test :: Δ) (programGraph (parallelLeaf X true) (suc z) tape).not := by
          exact weaken (weaken absent P.not) test
        have good := zeroBranchIntro equalityTest (conjunction X (reverseRaw X)) (constantOne 2)
          (suc z) tape (weaken noEq test) ⟨Derivation.hypothesis List.mem_cons_self⟩
        obtain ⟨b⟩ := bad
        obtain ⟨g⟩ := good
        exact ⟨.implicationIntroduction (.implicationElimination b g)⟩
    obtain ⟨yes⟩ := yes
    obtain ⟨no⟩ := zeroBranchIntro equalityTest Y (constantOne 2) z tape noEq off
    exact ⟨disjunctionElimination (excludedMiddle P) (.implicationIntroduction yes) (.implicationIntroduction no)⟩

theorem positiveBranch {n : Nat} (test fallback : Program n) (xs : Fin n → OTerm α)
    (reject : ∀ (Δ : List (Formula α)), (∀ φ ∈ Γ, φ ∈ Δ) →
      D B Δ (programGraph test (suc z) xs).not → G B Δ test z xs) :
    G B Γ (branch test fallback (constantOne n)) (suc z) xs ↔
      D B Γ (programGraph test (suc z) xs ⊔ programGraph fallback (suc z) xs) := by
  let P := programGraph test (suc z) xs
  constructor
  · intro held
    have absent : D B (P.not :: Γ) P.not := ⟨.hypothesis List.mem_cons_self⟩
    obtain ⟨done⟩ := zeroBranchElim test fallback (constantOne n) (suc z) xs
      (reject _ (fun _ mem => List.mem_cons_of_mem _ mem) absent) (weaken held P.not)
    exact ⟨.implicationIntroduction done⟩
  · intro either
    have positive : G B (P :: Γ) (branch test fallback (constantOne n)) (suc z) xs :=
      successorBranchIntro test fallback (constantOne n) (suc z) z xs ⟨.hypothesis List.mem_cons_self⟩
        (oneConstantValue xs)
    have absent : D B (P.not :: Γ) P.not := ⟨.hypothesis List.mem_cons_self⟩
    obtain ⟨fallbackGraph⟩ := weaken either P.not
    obtain ⟨negative⟩ := zeroBranchIntro test fallback (constantOne n) (suc z) xs
      (reject _ (fun _ mem => List.mem_cons_of_mem _ mem) absent)
      ⟨.implicationElimination fallbackGraph (.hypothesis List.mem_cons_self)⟩
    obtain ⟨affirmative⟩ := positive
    exact ⟨disjunctionElimination (excludedMiddle P) (.implicationIntroduction affirmative)
      (.implicationIntroduction negative)⟩

theorem exact_ParallelRelationCases (X : Program 2) (flag : Bool) (a b : OTerm α) :
    G B Γ (parallelRelation X flag) (suc z) ![a,b] ↔
      D B Γ (programGraph (parallelLeaf X flag) (suc z) ![a,b] ⊔
        programGraph (parallelLookup X flag) (suc z) ![a,b]) :=
  positiveBranch (parallelLeaf X flag) (parallelLookup X flag) ![a,b]
    (fun Δ _ h => (exact_OpenParallelLeaf X flag B α Δ a b).2.2 h)

theorem exact_ParallelRelationFromEquality (X : Program 2) (flag : Bool) (a b : OTerm α)
    (same : D B Γ (eqn a b)) : D B Γ (imageRelation (parallelRelation X) flag a b) :=
  successorBranchIntro (parallelLeaf X flag) (parallelLookup X flag) (constantOne 2) (suc z) z ![a,b]
    ((exact_OpenParallelLeaf X flag B α Γ a b).1 same) (oneConstantValue ![a,b])

private theorem fromEdges (X : Program 2) (a b : OTerm α)
    (left : G B Γ X (suc z) ![a,b]) (right : G B Γ X (suc z) ![b,a]) :
    D B Γ (imageRelation (parallelRelation X) true a b) :=
  successorBranchIntro (parallelLeaf X true) (parallelLookup X true) (constantOne 2) (suc z) z ![a,b]
    ((exact_OpenParallelLeaf X true B α Γ a b).2.1 rfl left right) (oneConstantValue ![a,b])

theorem exact_ParallelContainsRawBothWays (X : Program 2) : ContainsRawBothWays (parallelRelation X) X := by
  intro B α Γ a b left right
  let A := eqn a b
  let B₁ := programGraph X (suc z) ![a,b]
  let B₂ := eqn b a
  let goal := imageRelation (parallelRelation X) true a b
  have same : D B (A :: Γ) goal := exact_ParallelRelationFromEquality X true a b ⟨.hypothesis List.mem_cons_self⟩
  have across : D B (B₁ :: Γ) goal := by
    have eqBack : D B (B₂ :: B₁ :: Γ) goal := exact_ParallelRelationFromEquality X true a b
      ((show D B (B₂ :: B₁ :: Γ) B₂ from ⟨.hypothesis List.mem_cons_self⟩).map symm)
    have both : D B (programGraph X (suc z) ![b,a] :: B₁ :: Γ) goal :=
      fromEdges X a b ⟨.hypothesis (List.mem_cons_of_mem _ List.mem_cons_self)⟩
        ⟨.hypothesis List.mem_cons_self⟩
    obtain ⟨r⟩ := weaken right B₁
    obtain ⟨e⟩ := eqBack
    obtain ⟨d⟩ := both
    exact ⟨disjunctionElimination r (.implicationIntroduction e) (.implicationIntroduction d)⟩
  obtain ⟨l⟩ := left
  obtain ⟨e⟩ := same
  obtain ⟨d⟩ := across
  exact ⟨disjunctionElimination l (.implicationIntroduction e) (.implicationIntroduction d)⟩

#print axioms exact_OpenParallelLeaf
#print axioms exact_ParallelRelationCases
#print axioms exact_ParallelRelationFromEquality
#print axioms exact_ParallelContainsRawBothWays

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeParallelLeafProofV1
