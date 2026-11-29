module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasuredAdmissionTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasuredAdmissionExistentialProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderCasesProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypeMembershipSupportProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalQuotientComparisonProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasuredAdmissionGuardsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionRecover)
open ID1Completion.InternalControlGraphSupportProof (projectionValue)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalQuotientComparisonProof (orLeft orRight)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralTypeMembershipTargets (literalChoices literalMembership)
open NumberedWindowInternalLiteralTypeMembershipSupportProof (memberToChoices choicesToMember)
open NumberedWindowInternalSettingsGrammarGuardNumericTargets (GrammarTypeInclusion)
open NumberedWindowInternalFactoredAuxOwnCoverTargets (headsTerm typesTerm)
open NumberedWindowInternalSparseScratchMembership (scratchMember)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasuredAdmissionTargetsV1
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasuredAdmissionExistentialProofV1 (earlierMeasured)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderCasesProofV2 (stationaryCases)
open Paper16AccessibilityMilestoneStructuralStackAdmissionOpenTargetsV1 (valid)
open Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3 (literalMember)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (hyp mp andL andR)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem inChoices (codes : List Nat) (k : Nat) (x : OTerm α)
    (present : k ∈ codes) (equal : D B Γ (eqn x (numeral k))) :
    D B Γ (literalChoices codes x) := by
  induction codes with
  | nil => simp at present
  | cons first rest ih =>
    rcases List.mem_cons.mp present with rfl | later
    · exact equal.map orLeft
    · exact (ih later).map orRight

private theorem widenChoices (source target : List Nat) (x : OTerm α)
    (included : ∀ k ∈ source, k ∈ target)
    (held : D B Γ (literalChoices source x)) : D B Γ (literalChoices target x) := by
  induction source generalizing Γ with
  | nil =>
    obtain ⟨falsehood⟩ := held
    exact ⟨Derivation.explosion falsehood⟩
  | cons h t ih =>
    apply stationaryCases held
    · exact inChoices target h x (included h (by simp))
        (show D B (eqn x (numeral h) :: Γ) (eqn x (numeral h)) from hyp)
    · exact ih (fun k hk => included k (List.mem_cons_of_mem _ hk))
        (show D B (literalChoices t x :: Γ) (literalChoices t x) from hyp)

theorem selectedLiteralMember (codes : List Nat) (x : OTerm α)
    (accepted : D B Γ (valid (literalMember codes) x)) : D B Γ (literalMembership codes x) := by
  let xs : Fin 1 → OTerm α := ![x]
  let n := Encodable.encode codes
  apply compositionRecover scratchMember ![literal 1 n,.projection 0] (suc z) xs ![numeral n,x] accepted
  intro i
  exact Fin.cases (literalGraph n xs) (Fin.cases (projectionValue 0 xs) (fun j => Fin.elim0 j)) i

theorem grammarHead (s : Settings) (HV : Program 1) (x : OTerm α)
    (accepted : D B Γ (valid (conjunction HV (literalMember s.window.2)) x)) :
    D B Γ (memberGraph (headsTerm s α) x) := by
  obtain ⟨both⟩ := conjunctionRecover HV (literalMember s.window.2) ![x] accepted
  exact selectedLiteralMember s.window.2 x ⟨Derivation.conjunctionRight both⟩

theorem grammarType (s : Settings) (TV : Program 1) (x : OTerm α)
    (included : GrammarTypeInclusion s)
    (accepted : D B Γ (valid (conjunction TV (literalMember s.window.1)) x)) :
    D B Γ (memberGraph (typesTerm s α) x) := by
  obtain ⟨both⟩ := conjunctionRecover TV (literalMember s.window.1) ![x] accepted
  have member := selectedLiteralMember s.window.1 x ⟨Derivation.conjunctionRight both⟩
  exact choicesToMember s.types x (widenChoices s.window.1 s.types x included
    (memberToChoices s.window.1 x member))

theorem earlierTerm (F : Program 1) (s : Settings) (T A : Program 1)
    (raw child : OTerm α) (lower : D B Γ (ltF child raw))
    (previous : D B Γ (measuredBelow F s T A raw)) (validity : D B Γ (valid T child)) :
    D B Γ (measuredExists F s true child) :=
  mp (andL (earlierMeasured F s T A raw child lower previous)) validity

theorem earlierArgs (F : Program 1) (s : Settings) (T A : Program 1)
    (raw child : OTerm α) (lower : D B Γ (ltF child raw))
    (previous : D B Γ (measuredBelow F s T A raw)) (validity : D B Γ (valid A child)) :
    D B Γ (measuredExists F s false child) :=
  mp (andR (earlierMeasured F s T A raw child lower previous)) validity

#print axioms selectedLiteralMember
#print axioms grammarHead
#print axioms grammarType
#print axioms earlierTerm
#print axioms earlierArgs

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasuredAdmissionGuardsProofV1
