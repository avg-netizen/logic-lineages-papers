module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorRootTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepExtTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedRawWrappedCasesTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawInstallationTargetsV1

/-! Original RawDispatch on the actual typed constructor loop, with its
source-head recovery paid by the installed constructor head and literal least
guards. Unlike the older conditional interface, no SourceHeadCell premise is
assumed. The original RawDispatch conclusion is unchanged. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorDispatchTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open SourceComputabilityFormulaSupportProof (numeral)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH)
open NumberedWindowInternalLiteralBetaLeafProof (withBetaLeaf)
open NumberedWindowInternalNeutralFactsTargets (D atom)
open NumberedWindowInternalSparseFieldCell (cellHead)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (ConstructorPrograms)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawInstallationTargetsV1 (typedStrictDualRaw)
open Paper16AccessibilityMilestoneConstructorStepExtTargetsV1 (constructorExt)
open Paper16AccessibilityMilestoneConstructorStepRawCasesTargetsV1 (RawDispatch)
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headFrontLeaf)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (StackPrograms carrierOn)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)

variable {S : Spine.Signature} {K : List Ty} {W : List ProbeTy}

/-- Rule exhaustion on the typed raw loop under the constructor extension. -/
def HeaderRawDispatchOnTypedLoop : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W) (c : Nat)
    (P : StackPrograms) (Q : ConstructorPrograms) (C₀ W₀ : Program 3) (Qr : ConstructorPrograms)
    (C : Program 3) (s : Settings) (Vb : Program 1) (U : Program 2) (leaves : Nat → Program 3)
    (Ann : Program 1) (rawBase base : Program 2) (rawT V T : Program 1) (L₁ : Program 3),
    A.raw = constructorExt S K C₀ A.contextGuard A.typeGuard A.scalar W₀ A.least
      (chosenH A.probes W) Qr
      (typedStrictDualRaw C s (withBetaLeaf Vb U (headFrontLeaf leaves)) Ann rawBase base rawT V T) →
    P.head = Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1.constructorHead →
    A.least = NumberedWindowInternalLiteralAtomicLeastGuardProof.guardedLeast
      (NumberedWindowInternalLiteralHeaderLeastGuardProof.headerLeast L₁) →
    RawDispatch A c P Q

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorDispatchTargetsV1
