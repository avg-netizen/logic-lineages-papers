module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneHeadWindowTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneHeadPacketV2
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralEnrichedEdgeReversalProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLeastOnFixedPointProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralRoundObserverInterfaceProof

/-! Same installed window and packet as the head-window selection.
Retain the original proof components used to move a raw child to its
actual least representative in the same window. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildSelectionTargetsV2

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowInternalFreshProbeDispatchOriginalWindowTargets (sourceWindow)
open NumberedWindowInternalFreshProbeDispatchOriginalWindowChecks (exact_OriginalValidWindow)
open NumberedWindowInternalLiteralAddressedChildReportsProof (hop)
open NumberedWindowInternalLiteralAtomicRawGuardProof (guardedRaw)
open NumberedWindowInternalLiteralBetaLeafProof (InstanceFit withBetaLeaf)
open NumberedWindowInternalLiteralBiAuxBaseWindowLiftProof (joinedBiAuxBase)
open NumberedWindowInternalLiteralConcreteBetaJoinedRulesProof (BetaJoinedRulesAt)
open NumberedWindowInternalLiteralConcreteLambdaJoinedRulesProof (exact_ConcreteLambdaJoinedRulesAt)
open NumberedWindowInternalLiteralFiniteScalarGuardProof (finiteCodes finiteScalar)
open NumberedWindowInternalLiteralHopCarrier (rawWithTarget)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open NumberedWindowInternalLiteralLambdaFrameProof (lambdaFallback)
open NumberedWindowInternalLiteralNormalizedAuxSyntaxProof (unitAuxSyntax)
open NumberedWindowInternalLiteralPackedLeastOnProof (packedLeastOn)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (ShiftHitFit singletonBound)
open NumberedWindowInternalLiteralSingletonDepthNumericProof (DepthInstanceFit zeroDepthInstance)
open NumberedWindowInternalLiteralSingletonLambdaInstanceProof
  (exact_SingletonLambdaLiteralsInstanceConstructor)
open NumberedWindowInternalLiteralSingletonLambdaMachineProof (singletonLambda)
open NumberedWindowInternalLiteralSingletonShiftHitAtomsMachineProof
  (shiftHitLiterals exact_ShiftHitLiteralsFit)
open NumberedWindowInternalLiteralStrictDualChildProof (strictDualRaw)
open NumberedWindowInternalLiteralStrictMeasuredMemoTransportProof (selectedBiAuxType)
open NumberedWindowInternalLiteralStrictMeasuredScratchProof (measuredStrictCover)
open NumberedWindowInternalLiteralTypedMemoLeastLawsProof (memoFilteredLeast)
open NumberedWindowInternalLiteralTypedMemoUnfoldingProof (recursiveTypedMemo)
open NumberedWindowInternalSparseApplicationFrontend (applicationGuard applicationCore)
open NumberedWindowInternalSparseCanonicalAddressThinDefinitions (addressScalar)
open NumberedWindowInternalSparseTypedRawTargets (ActualRawSyntax)
open NumberedWindowOriginalFixedSeedCoverageProof (exact_FixedWindowSeedsCovered)
open NumberedWindowOriginalFixedSettingsProof (exact_FixedGrammarTypeInclusion exact_FixedHeadPairsSymmetric)
open Paper16AccessibilityMilestoneInstalledPacketV2 (installedOfPacket)
open Paper16AccessibilityMilestoneJoinedWindowSelectionV2 (exact_OriginalFiniteCodesIncluded)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)
open NumberedWindowInternalLiteralTypedMemoLeastLawsProof (MemoSelectedReports)
open Paper16AccessibilityMilestoneTargetsV2
  (CarrierTypingCases TypedCarrierComputability AllTerms)
open Paper16AccessibilityMilestoneFreshApplicationTargetsV2 (FreshAddressCarrier FreshSeedLeast)

open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalLiteralRankForwardRowsProof (OpenRankTypeGuards)
open NumberedWindowScalarAlgorithm (Settings)

open NumberedWindowInternalCoverNamedLeafMeasureTargets (namedMeasureBase)
open Paper16AccessibilityMilestoneVariableFrontSyntaxTargetsV2 (variableFrontSyntax)
open Paper16AccessibilityMilestoneVariableFrontWindowTargetsV2 (variableFrontWindow)
open NumberedWindowInternalCoverSelectedValidityTargets (selectedValidity)
open Paper16AccessibilityMilestoneLambdaClipWindowTargetsV2 (lambdaClipWindow)
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headFrontLeaf headOther)
open Paper16AccessibilityMilestoneTypeFrontWindowTargetsV2 (atomTypeFront typeFront)

open NumberedWindowCopyAlgorithm (Entries)
open NumberedWindowRawExchangeSymmetryTargets (HeadPairsSymmetric)
open NumberedWindowInternalLiteralCoveredMemo (WindowSeedsCovered)
open NumberedWindowInternalSettingsGrammarGuardNumericTargets (GrammarTypeInclusion)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ValidWindow)
open NumberedWindowInternalFreshProbeParsedTyped (Inputs)
open NumberedWindowInternalLiteralDirectCarrierInstalledProof (Packet)
open NumberedWindowInternalLiteralAddressedChildReportsProof (S)
open NumberedWindowInternalLiteralEnrichedEdgeReversalProof (CanReverse)
open NumberedWindowInternalLiteralLeastOnFixedPointProof (WindowEndpoints)
open NumberedWindowInternalLiteralRoundObserverTargets (Preserves)

structure MemoTransportLaws (C : Program 3) (s : Settings) (Q : Program 3)
    (Base : Program 4) : Prop where
  reverse : CanReverse Base
  endpoints : WindowEndpoints Q (recursiveTypedMemo Base)
  stable : Preserves (recursiveTypedMemo Base) (packedLeastOn C (recursiveTypedMemo Base) s)

def HeadJoinedRulesWithLeastLaws : Prop :=
  ∀ (xs : Entries) (s : Settings) (P : List ProbeTy)
    (valid : ValidWindow s P) (seeds : WindowSeedsCovered s) (symmetric : HeadPairsSymmetric s.equivalentHeads)
    (grammar : GrammarTypeInclusion s) (included : ∀ t ∈ finiteCodes P, t ∈ s.window.1)
    (mk : Program 1 → Program 2)
    (mkFit : ∀ Vs : Program 1, ActualRawSyntax Vs → InstanceFit (mk Vs)),
    ∃ (cv tv : Program 1) (U X base₀ : Program 2) (T V₀ baseM₀ : Program 1)
      (leaves : Nat → Program 3) (other₀ : Program 3) (placed : Inputs),
      let Tg := selectedBiAuxType s T tv
      let V := variableFrontSyntax tv (selectedValidity V₀)
      let baseM := namedMeasureBase baseM₀
      let base := variableFrontWindow Tg (lambdaClipWindow (atomTypeFront base₀))
      let C := measuredStrictCover V tv baseM
      let W := joinedAuxiliaryWindow s base Tg V tv baseM
      let Base := joinedBiAuxBase s X base Tg V tv baseM
      let L₀ := packedLeastOn C (recursiveTypedMemo Base) s
      let L := memoFilteredLeast C Base s
      let i := finiteScalar (addressScalar cv tv W L) (finiteCodes P)
      let Va := unitAuxSyntax V tv
      let leaf := withBetaLeaf Va U (headFrontLeaf leaves)
      let raw := guardedRaw (strictDualRaw C s leaf (lambdaFallback (headOther other₀)) base base Tg Va Tg)
      ActualRawSyntax Va ∧ U = mk Va ∧
      InstanceFit U ∧ Packet xs s P i cv tv raw L (applicationCore L) placed ∧
      placed.applicationGuard = applicationGuard i L ∧
      MemoTransportLaws C s W Base ∧
      MemoSelectedReports C s Base ∧
      OpenRankTypeGuards P Tg tv ∧
      (∀ c : Nat, let R := rawWithTarget i cv tv raw L
        let data := S i cv tv R L
        BetaJoinedRulesAt data i (applicationGuard i L) (hop cv tv R L) L₀ L U P placed c)

def HeadLambdaWindowWithLeastLaws : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty), DecisionSourceUniverse.Closed K →
    ∃ (A : InstalledWindow S K (sourceWindow K)) (H : Program 2) (seed : Program 3)
      (V₀ : Program 1) (leaves : Nat → Program 3) (other : Program 3)
      (base₀ : Program 2) (T baseM₀ : Program 1) (L₀ : Program 3) (X : Program 2),
      let s := fixed S K
      let V := variableFrontSyntax A.typeGuard (selectedValidity V₀)
      let baseM := namedMeasureBase baseM₀
      let base := variableFrontWindow (selectedBiAuxType s T A.typeGuard) (lambdaClipWindow (atomTypeFront base₀))
      let Va := unitAuxSyntax V A.typeGuard
      let shift := shiftHitLiterals Va H
      let depth := singletonLambda Va shift (singletonBound Va shift seed)
      let U := zeroDepthInstance depth
      let Tg := selectedBiAuxType s T A.typeGuard
      let C := measuredStrictCover V A.typeGuard baseM
      let Q := joinedAuxiliaryWindow s base Tg V A.typeGuard baseM
      let Base := joinedBiAuxBase s X base Tg V A.typeGuard baseM
      let leaf := withBetaLeaf Va U (headFrontLeaf leaves)
      ActualRawSyntax Va ∧ ShiftHitFit H ∧ DepthInstanceFit seed ∧ ShiftHitFit shift ∧
      DepthInstanceFit depth ∧ InstanceFit U ∧
      A.raw = guardedRaw (strictDualRaw C s leaf (lambdaFallback (headOther other)) base base Tg Va Tg) ∧
      A.scalar = finiteScalar
        (addressScalar A.contextGuard A.typeGuard
          (joinedAuxiliaryWindow s base Tg V A.typeGuard baseM) A.least)
        (finiteCodes (sourceWindow K)) ∧
      A.application = applicationCore A.least ∧
      A.probes.applicationGuard = applicationGuard A.scalar A.least ∧
      A.least = memoFilteredLeast C Base s ∧
      L₀ = packedLeastOn C (recursiveTypedMemo Base) s ∧
      MemoTransportLaws C s Q Base ∧
      MemoSelectedReports C s Base ∧
      OpenRankTypeGuards (sourceWindow K) Tg A.typeGuard ∧
      ∀ c : Nat, BetaJoinedRulesAt A.presentation A.scalar (applicationGuard A.scalar A.least)
        (hop A.contextGuard A.typeGuard
          (rawWithTarget A.scalar A.contextGuard A.typeGuard A.raw A.least) A.least)
        L₀ A.least U (sourceWindow K) A.probes c

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildSelectionTargetsV2
