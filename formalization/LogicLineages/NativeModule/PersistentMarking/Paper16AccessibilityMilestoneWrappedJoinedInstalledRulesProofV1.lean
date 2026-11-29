module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedInstalledRulesTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedApplicationCasesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedArithmeticProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedBodyInversionProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedForwardProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralFreshNeutralBridgeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalProbeChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalPullbackChecks

/-! Frozen target SHA-256 b9127b3c2202a1c73e0bee728f16ba29e22cfcee8d4317e5951be40cb1ea2ed6.
The original probe and edge rules use the installed presentation throughout. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedInstalledRulesProofV1

open LogicLineages.OrdinalComparison.TerminationOrdering
open NumberedWindowGuardedGraphTargets (InputGuards)
open NumberedWindowInternalAtomicRefinement (bottomSource freeSource)
open NumberedWindowInternalDirectCoreTargets (dCore)
open NumberedWindowInternalDirectTypedListTargets (jRaw)
open NumberedWindowInternalFreshProbeParsedTyped (chosenA chosenH)
open NumberedWindowInternalLiteralAtomicLeastGuardProof (guardedLeast)
open NumberedWindowInternalLiteralAtomicRawGuardProof (guardedRaw)
open NumberedWindowInternalLiteralBetaApplicationComputabilityProof (ApplicationOutput)
open NumberedWindowInternalLiteralConcreteStrictMeasuredInversionProof (InstalledNeutralInversion)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalLiteralFreshNeutralBridgeProof (exact_LiteralFreshFromNeutral)
open NumberedWindowInternalLiteralFullAuxiliaryDecoratorProof (fullAuxiliaryDecorator)
open NumberedWindowInternalLiteralHeaderLeastGuardProof (headerLeast)
open NumberedWindowInternalLiteralNeutralAtomProof (neutralSource)
open NumberedWindowInternalLiteralNeutralResidualProof (Body Step)
open NumberedWindowInternalLiteralNormalizedAuxSyntaxProof (unitAuxSyntax)
open NumberedWindowInternalLiteralStrictDualChildProof (strictDualRaw)
open NumberedWindowInternalNeutralFactsTargets (Arithmetic)
open NumberedWindowInternalProbeChecks (exact_TypedComputabilityImpliesMembership)
open NumberedWindowInternalPullbackChecks (exact_InternalPullback)
open NumberedWindowInternalPullbackTargets (Pullback)
open Paper16AccessibilityMilestoneTypedRowsTargetsV2 (windowApp windowHop)
open Paper16AccessibilityMilestoneWrappedJoinedApplicationCasesProofV1 (exact_BetaApplicationCasesFromBodyChildReattachment)
open Paper16AccessibilityMilestoneWrappedJoinedArithmeticProofV1 (exact_OpenWrappedArithmetic)
open Paper16AccessibilityMilestoneWrappedJoinedBodyInversionProofV1 (exact_NeutralInversionFromBodyChildReattachment)
open Paper16AccessibilityMilestoneWrappedJoinedForwardProofV1 (exact_ConstructorFunctionExtension)
open Paper16AccessibilityMilestoneWrappedJoinedForwardTargetsV1 (RawFunctionExtension)
open Paper16AccessibilityMilestoneWrappedJoinedInstalledRulesTargetsV2

theorem exact_JoinedAtFromArithmetic : JoinedAtFromArithmetic := by
  intro S K P A L₀ U c p h probeEq inversion arithmetic forward output beta
  obtain ⟨_,_,_,_,_,guards,_,_,total,parsed,aligned⟩ := A.installed.1
  let d := dCore A.scalar A.path permutation
  have inputs : InputGuards A.scalar (jRaw A.scalar) A.path d p := by
    rw [← probeEq]
    exact guards
  have pullback : Pullback A.presentation p c :=
    exact_InternalPullback A.scalar (jRaw A.scalar) A.path d p c inputs forward
  have lifted : Arithmetic A.presentation A.probes.applicationGuard h neutralSource bottomSource freeSource c := by
    rw [probeEq]
    exact arithmetic
  have fresh := exact_LiteralFreshFromNeutral A.probes P A.presentation h neutralSource bottomSource c
    parsed (aligned c) lifted
  have back : Pullback A.presentation A.probes.applicationGuard c := by
    rw [probeEq]
    exact pullback
  exact ⟨inversion,arithmetic,forward,pullback,output,beta,fresh,
    exact_TypedComputabilityImpliesMembership A.presentation A.probes.applicationGuard
      (chosenH A.probes P) (chosenA A.probes) c back (total c) fresh⟩

theorem exact_JoinedAtFromBodyChildReattachment : JoinedAtFromBodyChildReattachment := by
  intro S K P A s X base U T V baseM leaves other W₀ Qc Tg C Q Base E L₀ leaf old
    rawEq least scalarEq reverse ends stable selected types probeEq c child forward output
  have inversion := exact_NeutralInversionFromBodyChildReattachment S K P A s X base T V baseM
    leaf other W₀ Qc rawEq least scalarEq reverse ends stable selected types c child
  have beta := exact_BetaApplicationCasesFromBodyChildReattachment S K P A s X base U T V baseM
    leaves other W₀ Qc rawEq least scalarEq reverse ends stable selected types c child
  let structureLeast := headerLeast (fullAuxiliaryDecorator L₀)
  let original := strictDualRaw C s leaf other base base Tg (unitAuxSyntax V A.typeGuard) Tg
  have extension : RawFunctionExtension (guardedRaw original) A.raw := by
    change RawFunctionExtension old A.raw
    rw [rawEq]
    exact exact_ConstructorFunctionExtension S K C A.contextGuard A.typeGuard A.scalar W₀ A.least
      (chosenH A.probes P) Qc old
  have leastCore : A.least = guardedLeast structureLeast := least
  have arithmetic : Arithmetic A.presentation (windowApp A) (windowHop A) neutralSource bottomSource freeSource c := by
    have inv := inversion
    have out := output
    change InstalledNeutralInversion
      (Body A.scalar A.contextGuard A.typeGuard A.raw A.least) (windowApp A)
      (Step A.scalar A.contextGuard A.typeGuard A.raw A.least) c at inv
    change ApplicationOutput
      (Body A.scalar A.contextGuard A.typeGuard A.raw A.least) (windowApp A) neutralSource c at out
    change Arithmetic
      (Body A.scalar A.contextGuard A.typeGuard A.raw A.least) (windowApp A)
      (Step A.scalar A.contextGuard A.typeGuard A.raw A.least) neutralSource bottomSource freeSource c
    rw [leastCore] at inv out ⊢
    exact exact_OpenWrappedArithmetic A.scalar A.contextGuard A.typeGuard original A.raw structureLeast
      (windowApp A) c extension inv out
  exact exact_JoinedAtFromArithmetic S K P A L₀ U c probeEq inversion arithmetic forward output beta

#print axioms exact_JoinedAtFromArithmetic
#print axioms exact_JoinedAtFromBodyChildReattachment

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedInstalledRulesProofV1
