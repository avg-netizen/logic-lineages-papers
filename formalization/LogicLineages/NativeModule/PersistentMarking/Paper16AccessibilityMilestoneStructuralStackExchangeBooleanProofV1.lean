module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeBranchTargetsV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.ComputabilityKnowledge.GorbowVerifierNormalizationDefinitions
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphChoiceProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalBetaTotalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanSupportProof

/-! Open alternatives in the actual exchange bit computation, using original object disjunction.
Frozen target SHA-256 `99be9673f322a8d04e8925cebd11688b50aa37a2daa52905f684b3fcb420bef8`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeBooleanProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (constantZero conjunction)
open LogicLineages.ComputabilityKnowledge.GorbowVerifierNormalization (normalize)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchIntro zeroBranchElim successorBranchIntro)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue conjunctionAccept conjunctionRecover)
open ID1Completion.InternalAcceptanceNormalizationProof (normalizeAccept normalizeReject)
open ID1Completion.InternalBetaTotalityProof (addHyp disjunctionElimination)
open ID1Completion.InternalControlGraphChoiceProof (excludedMiddle)
open ID1Completion.InternalControlGraphSupportProof (valueUnique)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalLessThanSupportProof (oneConstantValue)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open ID1Completion.InternalTagArithmeticSupportProof (sucNeZeroApply)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeMemoTargetsV2 (exchangeEither)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)
open Paper16AccessibilityMilestoneStructuralStackExchangeBranchTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem notOneOfZero {n : Nat} (p : Program n) (xs : Fin n → OTerm α)
    (zero : G B Γ p z xs) : D B Γ (programGraph p (suc z) xs).not := by
  let claim := programGraph p (suc z) xs
  have present : G B (claim :: Γ) p (suc z) xs := ⟨.hypothesis List.mem_cons_self⟩
  obtain ⟨impossible⟩ := valueUnique p (suc z) z xs present (zero.map (fun d => addHyp d claim))
  exact ⟨.implicationIntroduction (sucNeZeroApply impossible)⟩

theorem exact_ExchangeConjunctionReject : ExchangeConjunctionReject := by
  intro n p q B α Γ xs rejected
  let P := programGraph p (suc z) xs
  let Q := programGraph q (suc z) xs
  let Both := programGraph (conjunction p q) (suc z) xs
  let Z := programGraph (conjunction p q) z xs
  have forward : D B (P :: Γ) Z := by
    have hp : G B (P :: Γ) p (suc z) xs := ⟨.hypothesis List.mem_cons_self⟩
    have bad : D B (P :: Γ) Q.not := by
      have hq : G B (Q :: P :: Γ) q (suc z) xs := ⟨.hypothesis List.mem_cons_self⟩
      obtain ⟨yes⟩ := conjunctionAccept p q xs (hp.map (fun d => addHyp d Q)) hq
      obtain ⟨no⟩ := rejected.map (fun d => addHyp (addHyp d P) Q)
      exact ⟨.implicationIntroduction (.implicationElimination no yes)⟩
    exact successorBranchIntro (normalize p) (constantZero n) (normalize q) z z xs
      (normalizeAccept p xs hp) (normalizeReject q xs bad)
  have backward : D B (P.not :: Γ) Z :=
    zeroBranchIntro (normalize p) (constantZero n) (normalize q) z xs
      (normalizeReject p xs ⟨.hypothesis List.mem_cons_self⟩) (constantZeroValue xs)
  obtain ⟨a⟩ := forward
  obtain ⟨b⟩ := backward
  exact ⟨disjunctionElimination (excludedMiddle P) (.implicationIntroduction a) (.implicationIntroduction b)⟩

theorem exchangeConjunctionZeroLeft {n : Nat} (p q : Program n) (xs : Fin n → OTerm α)
    (zero : G B Γ p z xs) : G B Γ (conjunction p q) z xs := by
  let Both := programGraph (conjunction p q) (suc z) xs
  have assumption : G B (Both :: Γ) (conjunction p q) (suc z) xs := ⟨.hypothesis List.mem_cons_self⟩
  obtain ⟨h⟩ := conjunctionRecover p q xs assumption
  obtain ⟨no⟩ := notOneOfZero p xs zero
  exact exact_ExchangeConjunctionReject n p q B α Γ xs
    ⟨.implicationIntroduction (.implicationElimination (addHyp no Both) (.conjunctionLeft h))⟩

theorem exchangeConjunctionZeroRight {n : Nat} (p q : Program n) (xs : Fin n → OTerm α)
    (zero : G B Γ q z xs) : G B Γ (conjunction p q) z xs := by
  let Both := programGraph (conjunction p q) (suc z) xs
  have assumption : G B (Both :: Γ) (conjunction p q) (suc z) xs := ⟨.hypothesis List.mem_cons_self⟩
  obtain ⟨h⟩ := conjunctionRecover p q xs assumption
  obtain ⟨no⟩ := notOneOfZero q xs zero
  exact exact_ExchangeConjunctionReject n p q B α Γ xs
    ⟨.implicationIntroduction (.implicationElimination (addHyp no Both) (.conjunctionRight h))⟩

theorem exact_OpenExchangeConjunctiveEither : ExchangeConjunctiveEither := by
  intro p q r B α Γ xs
  let test := conjunction p q
  let P := programGraph test (suc z) xs
  let Q := programGraph r (suc z) xs
  constructor
  · intro held
    apply Nonempty.intro
    change Derivation B Γ (P.not.imp Q)
    apply Derivation.implicationIntroduction
    let Δ := P.not :: Γ
    have stopped := exact_ExchangeConjunctionReject 4 p q B α Δ xs ⟨.hypothesis List.mem_cons_self⟩
    exact Classical.choice (zeroBranchElim test r (constantOne 4) (suc z) xs stopped
      (held.map (fun d => addHyp d P.not)))
  · intro held
    have yes : G B (P :: Γ) (exchangeEither test r) (suc z) xs :=
      successorBranchIntro test r (constantOne 4) (suc z) z xs ⟨.hypothesis List.mem_cons_self⟩
        (oneConstantValue xs)
    have no : G B (P.not :: Γ) (exchangeEither test r) (suc z) xs := by
      let Δ := P.not :: Γ
      have stopped := exact_ExchangeConjunctionReject 4 p q B α Δ xs ⟨.hypothesis List.mem_cons_self⟩
      obtain ⟨h⟩ := held
      exact zeroBranchIntro test r (constantOne 4) (suc z) xs stopped
        ⟨.implicationElimination (addHyp h P.not) (.hypothesis List.mem_cons_self)⟩
    obtain ⟨a⟩ := yes
    obtain ⟨b⟩ := no
    exact ⟨disjunctionElimination (excludedMiddle P) (.implicationIntroduction a) (.implicationIntroduction b)⟩

#print axioms exact_ExchangeConjunctionReject
#print axioms exchangeConjunctionZeroLeft
#print axioms exchangeConjunctionZeroRight
#print axioms exact_OpenExchangeConjunctiveEither

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeBooleanProofV1
