module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsSelectRawTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsSelectReductTargetsV2

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsInstalledSelectTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowInternalDirectCoreTargets (dCore)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalLiteralRootDispatchNumericProof (guard)
open NumberedWindowInternalNeutralFactsTargets (D)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot)
open NumberedWindowInternalSparseRawTick (rootTest)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (constructorArgument)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (compareConstructors)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (constructorHead)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (ConstructorPrograms smallerOn)
open Paper16AccessibilityMilestoneConstructorRuleRowsSelectRawTargetsV1 (selectRaw)
open Paper16AccessibilityMilestoneConstructorRuleRowsSelectTapeTargetsV3 (compiledSelect)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (StackPrograms argumentsOn computableOn)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)

/-- The installed Select root obligation on the original accepted raw witness.
The source and target use the exact least reports of one installed window. -/
def InstalledSelectReduct : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (c : Nat) (P : StackPrograms) (Q : ConstructorPrograms)
    (slot : Program 3) (oldRaw : Program 5) (bf ef : Program 2) (τ : Ty),
    DecisionSourceUniverse.Closed K → τ ∈ K →
    P.head = constructorHead →
    P.argument = constructorArgument A.scalar slot (K.map encodeTy) →
    Q.below = compareConstructors (dCore A.scalar A.path permutation) Q bf ef →
    A.raw = selectRaw A.contextGuard A.typeGuard
      (compiledSelect A.scalar A.least slot K Q (chosenH A.probes W)) oldRaw →
    ∀ (α : Type) (Γ : List (Formula α)) (ctx ty q w r src dst payload : OTerm α),
      let x := addressTerm ctx ty src
      let y := addressTerm ctx ty dst
      D A.presentation c Γ (eqn ty (numeral (encodeTy τ))) →
      D A.presentation c Γ (programGraph A.contextGuard (suc z) ![ctx]) →
      D A.presentation c Γ (programGraph A.typeGuard (suc z) ![ty]) →
      D A.presentation c Γ (programGraph A.raw (suc z) ![ctx,ty,q,w,r]) →
      D A.presentation c Γ (programGraph A.least (suc src) ![ctx,ty,q]) →
      D A.presentation c Γ (programGraph A.least (suc dst) ![ctx,ty,r]) →
      D A.presentation c Γ (programGraph rootTest (suc z) ![q,w,r]) →
      D A.presentation c Γ (programGraph (frameSlot 0 1) payload ![q,w,r]) →
      D A.presentation c Γ (programGraph (guard 2 3) (suc z) ![q,payload,r]) →
      D A.presentation c Γ (argumentsOn A P x) →
      D A.presentation c Γ (smallerOn A c P Q x) →
      D A.presentation c Γ (computableOn A τ y)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsInstalledSelectTargetsV1
