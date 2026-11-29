module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsLabelReductTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsScopedLabelTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsLabelUseTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsInstalledLabelTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.SourcePresentation
open ID1Completion.InternalControlGraph ID1Completion.InternalGraphComposition
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowInternalDirectCoreTargets (dCore)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalLiteralRootDispatchOpenProof (bit)
open NumberedWindowInternalLiteralRootDispatchNumericProof (guard)
open NumberedWindowInternalNeutralFactsTargets (D)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot)
open NumberedWindowInternalSparseRawTick (rootTest)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (constructorArgument)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (compareConstructors)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (constructorHead)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (ConstructorPrograms smallerOn)
open Paper16AccessibilityMilestoneConstructorRuleRowsScopedLabelTargetsV1 (scopedLabelRaw)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2
  (StackPrograms argumentsOn carrierOn typedOn computableOn)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)

/-- The two decreasing-label root branches of the actual installed raw
program, opened at the same scalar addresses and installed least runs. -/
def InstalledMarkLowerReduct : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (c : Nat) (P : StackPrograms) (Q : ConstructorPrograms)
    (slotLeast : Program 3) (oldRaw : Program 5) (bf ef : Program 2) (τ : Ty),
    τ ∈ K →
    P.head = constructorHead →
    P.argument = constructorArgument A.scalar slotLeast (K.map encodeTy) →
    Q.below = compareConstructors (dCore A.scalar A.path permutation) Q bf ef →
    A.raw = scopedLabelRaw A.contextGuard A.typeGuard A.scalar A.least slotLeast
      (K.map encodeTy) Q oldRaw →
    ∀ (α : Type) (Γ : List (Formula α)) (ctx ty q w r src dst payload : OTerm α),
      let x := addressTerm ctx ty src
      let y := addressTerm ctx ty dst
      D A.presentation c Γ (programGraph A.contextGuard (suc z) ![ctx]) →
      D A.presentation c Γ (programGraph A.typeGuard (suc z) ![ty]) →
      D A.presentation c Γ (programGraph A.raw (suc z) ![ctx,ty,q,w,r]) →
      D A.presentation c Γ (programGraph A.least (suc src) ![ctx,ty,q]) →
      D A.presentation c Γ (programGraph A.least (suc dst) ![ctx,ty,r]) →
      D A.presentation c Γ (bit rootTest ![q,w,r]) →
      D A.presentation c Γ (programGraph (frameSlot 0 1) payload ![q,w,r]) →
      (D A.presentation c Γ (bit (guard 0 1) ![q,payload,r]) ∨
        D A.presentation c Γ (bit (guard 1 0) ![q,payload,r])) →
      D A.presentation c Γ (carrierOn A c y) →
      D A.presentation c Γ (typedOn A τ y) →
      D A.presentation c Γ (argumentsOn A P x) →
      D A.presentation c Γ (smallerOn A c P Q x) →
      D A.presentation c Γ (computableOn A τ y)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsInstalledLabelTargetsV1
