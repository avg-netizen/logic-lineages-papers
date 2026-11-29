module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepInstallationTargetsV1

/-! Proofs of the installation equations (Fable G, 28 November 2026). Every statement is an
identity of program terms: the checks of the five-root raw program and the comparison read the
constructor programs only through `rank`, `base`, `extras`, `label`, `omega`.

The Select check is a fold over the literal routes of the window and, inside a route, over the
selected arguments; the identity is proved by the two list inductions. Everything else unfolds. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepInstallationProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH)
open NumberedWindowInternalLiteralCount (permutation)
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (guardedChildLeast)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (ConstructorPrograms)
open Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelTargetsV2 (canonicalLower)
open Paper16AccessibilityMilestoneConstructorRuleRowsFourRootsTargetsV1 (fourHeadRaw)
open Paper16AccessibilityMilestoneConstructorRuleRowsInstalledCopyTargetsV1 (guardedHeadRules)
open Paper16AccessibilityMilestoneConstructorRuleRowsSelectTapeTargetsV3
  (selectCopyChecks selectRoute selectBranches compiledSelect)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatRawTargetsV1 (compiledStat)
open Paper16AccessibilityMilestoneConstructorStepInstallationTargetsV1
open Paper16AccessibilityMilestoneConstructorStepRawCasesTargetsV1 (fiveRootRaw)
open Paper16AccessibilityMilestoneSelectedProgramsTargetsV10
  (selectedConstructors selectedOrderedConstructors)

private theorem lowerEq (i : Program 1) (G : Program 3) (types : List Nat)
    (Q : ConstructorPrograms) (b : Program 2) :
    canonicalLower i G types (withBelow Q b) = canonicalLower i G types Q := rfl

private theorem copyChecksEq (i : Program 1) (G : Program 3) (types : List Nat)
    (Q : ConstructorPrograms) (b : Program 2) (H : Program 2) (source : Program 5) :
    ∀ args : List (Ty × Program 5),
      selectCopyChecks i G types (withBelow Q b) H source args =
        selectCopyChecks i G types Q H source args
  | [] => rfl
  | (σ,arg) :: rest => by
    simp only [selectCopyChecks, copyChecksEq i G types Q b H source rest, lowerEq]

private theorem routeEq (i : Program 1) (L G : Program 3) (types : List Nat)
    (Q : ConstructorPrograms) (b : Program 2) (H : Program 2) (domains : List Ty) (τ : Ty) :
    selectRoute i L G types (withBelow Q b) H domains τ = selectRoute i L G types Q H domains τ := by
  simp only [selectRoute, copyChecksEq]

private theorem branchesEq (i : Program 1) (L G : Program 3) (types : List Nat)
    (Q : ConstructorPrograms) (b : Program 2) (H : Program 2) :
    ∀ routes : List (List Ty × Ty),
      selectBranches i L G types (withBelow Q b) H routes = selectBranches i L G types Q H routes
  | [] => rfl
  | (domains,τ) :: rest => by
    simp only [selectBranches, routeEq, branchesEq i L G types Q b H rest]

private theorem selectEq (i : Program 1) (L G : Program 3) (K : List Ty)
    (Q : ConstructorPrograms) (b : Program 2) (H : Program 2) :
    compiledSelect i L G K (withBelow Q b) H = compiledSelect i L G K Q H :=
  branchesEq i L G (K.map encodeTy) Q b H _

private theorem headRulesEq (cv tv i : Program 1) (L slot : Program 3) (types : List Nat)
    (Q : ConstructorPrograms) (b : Program 2) (raw : Program 5) :
    guardedHeadRules cv tv i L slot types (withBelow Q b) raw =
      guardedHeadRules cv tv i L slot types Q raw := rfl

private theorem fourEq (cv tv i : Program 1) (L slot : Program 3) (K : List Ty) (H : Program 2)
    (Q : ConstructorPrograms) (b : Program 2) (raw : Program 5) :
    fourHeadRaw cv tv i L slot K H (withBelow Q b) raw = fourHeadRaw cv tv i L slot K H Q raw := by
  unfold fourHeadRaw
  rw [selectEq, headRulesEq]

private theorem statEq (S : Spine.Signature) (K : List Ty) (C : Program 3) (i : Program 1)
    (W L childPath : Program 3) (count : Program 2) (Q : ConstructorPrograms) (b : Program 2) :
    compiledStat S K C i W L childPath count (withBelow Q b) =
      compiledStat S K C i W L childPath count Q := rfl

theorem exact_FiveRootRawIgnoresBelow : FiveRootRawIgnoresBelow := by
  intro S K W A C W₀ Q b oldRaw
  unfold fiveRootRaw
  rw [fourEq, statEq]

theorem exact_SelectedStackEquations : SelectedStackEquations := by
  intro S K W A slotGuard seed
  exact ⟨rfl, rfl⟩

theorem exact_AdmittedStackEquations : AdmittedStackEquations := by
  intro S K W A slotGuard seed
  exact ⟨rfl, rfl⟩

theorem exact_SelectedConstructorsInstallation : SelectedConstructorsInstallation := by
  intro S K W A P C slotGuard extrasFuel oldRaw headEq argumentEq rawEq
  have ignore := exact_FiveRootRawIgnoresBelow S K W A C slotGuard
    (selectedConstructors A slotGuard (ID1Completion.InternalAcceptance.constantZero 2))
    (selectedOrderedConstructors A slotGuard
      (Paper16AccessibilityMilestoneConstructorRuleRowsStatWitnessFuelTargetsV1.statPairFuel C
        (NumberedWindowArithmeticScalarTargets.fixed S K) K) extrasFuel).below oldRaw
  exact ⟨headEq, argumentEq, rfl, rfl, rfl, rawEq.trans ignore.symm⟩

#print axioms exact_FiveRootRawIgnoresBelow
#print axioms exact_SelectedStackEquations
#print axioms exact_AdmittedStackEquations
#print axioms exact_SelectedConstructorsInstallation

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepInstallationProofV1
