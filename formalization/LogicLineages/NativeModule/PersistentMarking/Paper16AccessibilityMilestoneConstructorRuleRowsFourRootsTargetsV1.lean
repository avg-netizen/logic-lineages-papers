module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsInstalledSelectTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsInstalledCopyTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFourRootsTargetsV1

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
open NumberedWindowInternalNeutralFactsTargets (D)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (constructorArgument)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (compareConstructors)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (constructorHead)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (ConstructorPrograms smallerOn)
open Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelTargetsV2 (rawRootAt)
open Paper16AccessibilityMilestoneConstructorRuleRowsInstalledCopyTargetsV1 (guardedHeadRules)
open Paper16AccessibilityMilestoneConstructorRuleRowsSelectRawTargetsV1 (selectRaw)
open Paper16AccessibilityMilestoneConstructorRuleRowsSelectTapeTargetsV3 (compiledSelect)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2
  (StackPrograms carrierOn typedOn argumentsOn computableOn)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)

def fourHeadRaw (cv tv i : Program 1) (L slot : Program 3) (K : List Ty) (H : Program 2)
    (Q : ConstructorPrograms) (raw : Program 5) : Program 5 :=
  selectRaw cv tv (compiledSelect i L slot K Q H)
    (guardedHeadRules cv tv i L slot (K.map encodeTy) Q raw)

/-- The four actual accepted root families on one installed raw checker
and its exact canonical least, path, typing checker and comparator. -/
def FourConstructorRootReducts : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (c : Nat) (P : StackPrograms) (Q : ConstructorPrograms)
    (slot : Program 3) (oldRaw : Program 5) (bf ef : Program 2) (τ : Ty),
    DecisionSourceUniverse.Closed K → τ ∈ K →
    P.head = constructorHead →
    P.argument = constructorArgument A.scalar slot (K.map encodeTy) →
    Q.below = compareConstructors (dCore A.scalar A.path permutation) Q bf ef →
    A.raw = fourHeadRaw A.contextGuard A.typeGuard A.scalar A.least slot K (chosenH A.probes W) Q oldRaw →
    ∀ (α : Type) (Γ : List (Formula α)) (ctx ty q w r src dst : OTerm α),
      let xs := ![ctx,ty,q,w,r]
      let x := addressTerm ctx ty src
      let y := addressTerm ctx ty dst
      D A.presentation c Γ (eqn ty (numeral (encodeTy τ))) →
      D A.presentation c Γ (programGraph A.contextGuard (suc z) ![ctx]) →
      D A.presentation c Γ (programGraph A.typeGuard (suc z) ![ty]) →
      D A.presentation c Γ (programGraph A.raw (suc z) xs) →
      D A.presentation c Γ (programGraph A.least (suc src) ![ctx,ty,q]) →
      D A.presentation c Γ (programGraph A.least (suc dst) ![ctx,ty,r]) →
      D A.presentation c Γ (carrierOn A c y) → D A.presentation c Γ (typedOn A τ y) →
      D A.presentation c Γ (argumentsOn A P x) → D A.presentation c Γ (smallerOn A c P Q x) →
      (D A.presentation c Γ (programGraph (rawRootAt 0 1) (suc z) xs) ∨
        D A.presentation c Γ (programGraph (rawRootAt 1 0) (suc z) xs) ∨
        D A.presentation c Γ (programGraph (rawRootAt 2 3) (suc z) xs) ∨
        D A.presentation c Γ (programGraph (rawRootAt 3 0) (suc z) xs)) →
      D A.presentation c Γ (computableOn A τ y)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFourRootsTargetsV1
