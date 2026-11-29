module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceNormalizationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphChoiceProof

/-! Accepted order tests expose their actual installed subprogram graphs.
Frozen target SHA-256: 2f96dac1a5d04fd7814bcfee0d84e5387aa2abc62e38624426b4e6dee2aa35d0. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderCasesProofV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchElim)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionRecover)
open ID1Completion.InternalAcceptanceNormalizationProof (normalizeRecover normalizeReject)
open ID1Completion.InternalBetaTotalityProof (disjunctionElimination)
open ID1Completion.InternalControlGraphChoiceProof (excludedMiddle)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalQuotientComparisonProof (orLeft orRight)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open LogicLineages.ComputabilityKnowledge.GorbowVerifierNormalization (normalize)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andI andL andR hyp wk)

attribute [local irreducible] programGraph

variable {body : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

theorem stationaryCases {f g goal : Formula α}
    (accepted : Nonempty (Derivation body Γ (f ⊔ g)))
    (left : Nonempty (Derivation body (f :: Γ) goal))
    (right : Nonempty (Derivation body (g :: Γ) goal)) :
    Nonempty (Derivation body Γ goal) := by
  obtain ⟨accepted⟩ := accepted
  obtain ⟨left⟩ := left
  obtain ⟨right⟩ := right
  exact ⟨disjunctionElimination accepted
    (Derivation.implicationIntroduction left) (Derivation.implicationIntroduction right)⟩

theorem eitherReport (p q : Program 2) (x' x : OTerm α)
    (held : Nonempty (Derivation body Γ (Accepted (either p q) x' x))) :
    Nonempty (Derivation body Γ (Accepted p x' x ⊔ Accepted q x' x)) := by
  let tape : Fin 2 → OTerm α := ![x', x]
  let left := Accepted p x' x
  apply stationaryCases ⟨excludedMiddle left⟩
  · exact ⟨orLeft (Derivation.hypothesis List.mem_cons_self)⟩
  · have rejected := normalizeReject p tape (show Nonempty (Derivation body (left.not :: Γ)
        (Accepted p x' x).not) from hyp)
    have q' := zeroBranchElim (normalize p) (normalize q) (constantOne 2)
      (suc z) tape rejected (wk held)
    obtain ⟨q⟩ := normalizeRecover q tape q'
    exact ⟨orRight q⟩

theorem conjunctReport (p q : Program 2) (x' x : OTerm α)
    (held : Nonempty (Derivation body Γ (Accepted (conjunction p q) x' x))) :
    Nonempty (Derivation body Γ (Accepted p x' x ⊓ Accepted q x' x)) :=
  conjunctionRecover p q ![x', x] held

theorem exact_ConstructorComparisonCases : ConstructorComparisonCases := by
  intro direct Q baseFuel extrasFuel body α Γ x' x held
  let be := multisetEarlier direct Q.base baseFuel
  let ee := multisetEarlier direct Q.extras extrasFuel
  let tail := conjunction labelSame ee
  let labelPart := either labelEarlier tail
  let baseTail := conjunction (baseSame Q) labelPart
  let basePart := either be baseTail
  let rest := conjunction (rankSame Q) basePart
  have split := eitherReport (rankEarlier Q) rest x' x held
  unfold comparisonCases
  apply stationaryCases split
  · exact ⟨orLeft (Derivation.hypothesis List.mem_cons_self)⟩
  · have rankReport := conjunctReport (rankSame Q) basePart x' x
      (show Nonempty (Derivation body (Accepted rest x' x :: Γ) (Accepted rest x' x)) from hyp)
    have underBase := eitherReport be baseTail x' x (andR rankReport)
    have baseCases : Nonempty (Derivation body (Accepted rest x' x :: Γ)
        (Accepted be x' x ⊔ (Accepted (baseSame Q) x' x ⊓
          (Accepted labelEarlier x' x ⊔ (Accepted labelSame x' x ⊓ Accepted ee x' x))))) := by
      apply stationaryCases underBase
      · exact ⟨orLeft (Derivation.hypothesis List.mem_cons_self)⟩
      · have baseReport := conjunctReport (baseSame Q) labelPart x' x
          (show Nonempty (Derivation body (Accepted baseTail x' x :: Accepted rest x' x :: Γ)
            (Accepted baseTail x' x)) from hyp)
        have underLabel := eitherReport labelEarlier tail x' x (andR baseReport)
        have labelCases : Nonempty (Derivation body
            (Accepted baseTail x' x :: Accepted rest x' x :: Γ)
            (Accepted labelEarlier x' x ⊔ (Accepted labelSame x' x ⊓ Accepted ee x' x))) := by
          apply stationaryCases underLabel
          · exact ⟨orLeft (Derivation.hypothesis List.mem_cons_self)⟩
          · obtain ⟨last⟩ := conjunctReport labelSame ee x' x
              (show Nonempty (Derivation body (Accepted tail x' x :: Accepted baseTail x' x ::
                Accepted rest x' x :: Γ) (Accepted tail x' x)) from hyp)
            exact ⟨orRight last⟩
        obtain ⟨both⟩ := andI (andL baseReport) labelCases
        exact ⟨orRight both⟩
    obtain ⟨both⟩ := andI (andL rankReport) baseCases
    exact ⟨orRight both⟩

#print axioms exact_ConstructorComparisonCases

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderCasesProofV2
