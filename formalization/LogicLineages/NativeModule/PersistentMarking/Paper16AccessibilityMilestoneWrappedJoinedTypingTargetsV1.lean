module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneArrowTypingInstallTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneFreshApplicationTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneTypedRowsTargetsV2
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralRankForwardRowsProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralBiAuxBaseWindowLiftProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralStrictMeasuredMemoTransportProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypedMemoLeastLawsProof

/-! Open application-result and type-split laws of the original arithmetic
accessibility proof. The application-result law is stated directly in the
installed source body for arbitrary `A.raw`; it reads the actual joined
forming window, filtered least and finite scalar. The type-split law uses
the installed literal probe leaves, with the same scalar and least. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedTypingTargetsV1

open LogicLineages.OrdinalComparison.TerminationOrdering
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowInternalFreshProbeDispatchOriginalWindowTargets (sourceWindow)
open NumberedWindowInternalFreshProbeParsedTyped (Inputs)
open NumberedWindowInternalLiteralBetaApplicationComputabilityProof (ApplicationOutput)
open NumberedWindowInternalLiteralBiAuxBaseWindowLiftProof (joinedBiAuxBase)
open NumberedWindowInternalLiteralFiniteScalarGuardProof (finiteCodes finiteScalar)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open NumberedWindowInternalLiteralLeastOnFixedPointProof (WindowEndpoints)
open NumberedWindowInternalLiteralNeutralAtomProof (neutralSource)
open NumberedWindowInternalLiteralPackedLeastOnProof (packedLeastOn)
open NumberedWindowInternalLiteralRankForwardRowsProof (OpenRankTypeGuards)
open NumberedWindowInternalLiteralRoundObserverTargets (Preserves)
open NumberedWindowInternalLiteralStrictMeasuredMemoTransportProof (selectedBiAuxType)
open NumberedWindowInternalLiteralStrictMeasuredScratchProof (measuredStrictCover)
open NumberedWindowInternalLiteralTypedMemoLeastLawsProof (memoFilteredLeast)
open NumberedWindowInternalLiteralTypedMemoUnfoldingProof (recursiveTypedMemo)
open NumberedWindowInternalSparseApplicationFrontend (applicationCore applicationGuard)
open NumberedWindowInternalSparseCanonicalAddressThinDefinitions (addressScalar)
open Paper16AccessibilityMilestoneArrowTypingInstallTargetsV2 (literalProbeWindow)
open Paper16AccessibilityMilestoneArrowTypingTargetsV2 (ApplicationResultCarrier)
open Paper16AccessibilityMilestoneFreshApplicationTargetsV2 (FreshAddressCarrier FreshSeedLeast)
open Paper16AccessibilityMilestoneLiteralPriorTypedV2 (literalPriorTypedInputs literalFreshScalarInputs)
open Paper16AccessibilityMilestoneOptionReinstallV2 (literalOptionInputs)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow CarrierTypingCases)

/-- The probes that can be chosen before a raw checker is supplied. -/
def literalInputs (i : Program 1) (L : Program 3) (placed : Inputs) : Inputs :=
  literalOptionInputs i L (literalFreshScalarInputs i (literalPriorTypedInputs i placed))

def ApplicationOutputOnJoinedWindow : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (A : InstalledWindow S K (sourceWindow K))
    (X base : Program 2) (T V baseM : Program 1),
    let s := fixed S K
    let Tg := selectedBiAuxType s T A.typeGuard
    let Q := joinedAuxiliaryWindow s base Tg V A.typeGuard baseM
    let C := measuredStrictCover V A.typeGuard baseM
    let Base := joinedBiAuxBase s X base Tg V A.typeGuard baseM
    let E := recursiveTypedMemo Base
    A.least = memoFilteredLeast C Base s →
    A.scalar = finiteScalar (addressScalar A.contextGuard A.typeGuard Q A.least)
      (finiteCodes (sourceWindow K)) →
    WindowEndpoints Q E → Preserves E (packedLeastOn C E s) →
    OpenRankTypeGuards (sourceWindow K) Tg A.typeGuard →
    ∀ c : Nat, ApplicationOutput A.presentation (applicationGuard A.scalar A.least) neutralSource c

/-- The literal probe installation computes its probe inputs from the scalar, least
and previous inputs. It is idempotent as a window and preserves its source body. -/
def LiteralProbeInstallation : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (A : InstalledWindow S K (sourceWindow K)),
    let B := literalProbeWindow A
    B.probes = literalInputs A.scalar A.least A.probes ∧
    B.scalar = A.scalar ∧ B.contextGuard = A.contextGuard ∧ B.typeGuard = A.typeGuard ∧
    B.raw = A.raw ∧ B.least = A.least ∧ B.application = A.application ∧
    B.presentation = A.presentation ∧ B.probes.applicationGuard = A.probes.applicationGuard ∧
    literalProbeWindow B = B

/-- The type split is on the input window itself. The fixed-probe equation is
satisfied by the output of `literalProbeWindow`. -/
def TypingFromLiteralFresh : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (A : InstalledWindow S K (sourceWindow K))
    (Q : Program 3),
    A.scalar = finiteScalar (addressScalar A.contextGuard A.typeGuard Q A.least)
      (finiteCodes (sourceWindow K)) →
    A.application = applicationCore A.least →
    A.probes.applicationGuard = applicationGuard A.scalar A.least →
    literalProbeWindow A = A →
    ∀ c : Nat, ApplicationResultCarrier A c → FreshAddressCarrier A c → FreshSeedLeast A c →
      CarrierTypingCases A c

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedTypingTargetsV1
