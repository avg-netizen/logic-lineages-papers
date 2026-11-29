module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsSelectTapeTargetsV3
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsLabelReductTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsSelectReductTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z eqn)
open SourceComputabilityFormulaSupportProof (numeral)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowInternalDirectCoreTargets (dCore)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalNeutralFactsTargets (D)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (constructorArgument)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (compareConstructors)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (constructorHead)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (ConstructorPrograms smallerOn)
open Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelTargetsV2 (endpointAddress)
open Paper16AccessibilityMilestoneConstructorRuleRowsSelectTapeTargetsV3 (compiledSelect)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (StackPrograms argumentsOn computableOn)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)

/-- Computability of the original Select reduct from acceptance by its actual
typed and canonical application test. Both endpoints are the physical
least-address reports on the same original five-field witness tape. -/
def SelectReductFromCanonicalGate : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (c : Nat) (P : StackPrograms) (Q : ConstructorPrograms)
    (slot : Program 3) (bf ef : Program 2) (τ : Ty),
    DecisionSourceUniverse.Closed K → τ ∈ K →
    P.head = constructorHead →
    P.argument = constructorArgument A.scalar slot (K.map encodeTy) →
    Q.below = compareConstructors (dCore A.scalar A.path permutation) Q bf ef →
    ∀ (α : Type) (Γ : List (Formula α)) (xs : Fin 5 → OTerm α) (x y : OTerm α),
    D A.presentation c Γ (eqn (xs 1) (numeral (encodeTy τ))) →
    D A.presentation c Γ (programGraph (endpointAddress A.least 2) x xs) →
    D A.presentation c Γ (programGraph (endpointAddress A.least 4) y xs) →
    D A.presentation c Γ (argumentsOn A P x) →
    D A.presentation c Γ (smallerOn A c P Q x) →
    D A.presentation c Γ (programGraph (compiledSelect A.scalar A.least slot K Q (chosenH A.probes W))
      (suc z) xs) →
    D A.presentation c Γ (computableOn A τ y)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsSelectReductTargetsV2
