module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepExtTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedTypingTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralJoinedForwardRuleProof

/-! The original forward-closure rule for the constructor extension. The
local raw contract uses just erasure and reintroduction at a literal
function-context witness. Every displayed derivation keeps its source body. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedForwardTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH)
open NumberedWindowInternalLiteralBiAuxBaseWindowLiftProof (joinedBiAuxBase)
open NumberedWindowInternalLiteralEnrichedEdgeProof (D)
open NumberedWindowInternalLiteralEnrichedEdgeReversalProof (CanReverse)
open NumberedWindowInternalLiteralFiniteScalarGuardProof (finiteCodes finiteScalar)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open NumberedWindowInternalLiteralJoinedRawFunctionLiftProof (selectedJoinedRaw)
open NumberedWindowInternalLiteralLeastOnFixedPointProof (WindowEndpoints)
open NumberedWindowInternalLiteralPackedLeastOnProof (packedLeastOn)
open NumberedWindowInternalLiteralRankForwardRowsProof (OpenRankTypeGuards)
open NumberedWindowInternalLiteralRoundObserverTargets (Preserves)
open NumberedWindowInternalLiteralStrictMeasuredMemoTransportProof (selectedBiAuxType)
open NumberedWindowInternalLiteralStrictMeasuredScratchProof (measuredStrictCover)
open NumberedWindowInternalLiteralTypedMemoLeastLawsProof (memoFilteredLeast MemoSelectedReports)
open NumberedWindowInternalLiteralTypedMemoUnfoldingProof (recursiveTypedMemo)
open NumberedWindowInternalPullbackTargets (ForwardRule)
open NumberedWindowInternalSparseApplicationFrontend (applicationGuard)
open NumberedWindowInternalSparseCanonicalAddressThinDefinitions (addressScalar)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z)
open NumberedWindowInternalSparseRawFunctionFrameTargets (functionWitnessTerm)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (ConstructorPrograms)
open Paper16AccessibilityMilestoneConstructorStepExtTargetsV1 (constructorExt)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)

structure RawFunctionExtension (original extended : Program 5) : Prop where
  erase : ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (c t q w r : OTerm α),
    D B Γ (programGraph extended (suc z) ![c,t,q,w,r]) →
    D B Γ (programGraph original (suc z) ![c,t,q,w,r])
  introduce : ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (c t q w r : OTerm α),
    D B Γ (programGraph original (suc z) ![c,t,q,functionWitnessTerm w,r]) →
    D B Γ (programGraph extended (suc z) ![c,t,q,functionWitnessTerm w,r])

def ConstructorFunctionExtension : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (C : Program 3) (cv tv i : Program 1) (W₀ L : Program 3)
    (H : Program 2) (Qc : ConstructorPrograms) (old : Program 5),
    RawFunctionExtension old (constructorExt S K C cv tv i W₀ L H Qc old)

def ForwardOnConstructorWindow : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (P : List ProbeTy) (A : InstalledWindow S K P)
    (s : Settings) (X base : Program 2) (T V baseM : Program 1) (leaf : Nat → Program 3)
    (other W₀ : Program 3) (Qc : ConstructorPrograms),
    let Tg := selectedBiAuxType s T A.typeGuard
    let C := measuredStrictCover V A.typeGuard baseM
    let Q := joinedAuxiliaryWindow s base Tg V A.typeGuard baseM
    let Base := joinedBiAuxBase s X base Tg V A.typeGuard baseM
    let E := recursiveTypedMemo Base
    let L₀ := packedLeastOn C E s
    let old := selectedJoinedRaw s base Tg V A.typeGuard baseM leaf other
    A.raw = constructorExt S K C A.contextGuard A.typeGuard A.scalar W₀ A.least
      (chosenH A.probes P) Qc old →
    A.least = memoFilteredLeast C Base s →
    A.scalar = finiteScalar (addressScalar A.contextGuard A.typeGuard Q A.least) (finiteCodes P) →
    CanReverse Base → WindowEndpoints Q E → Preserves E L₀ → MemoSelectedReports C s Base →
    OpenRankTypeGuards P Tg A.typeGuard →
    ∀ c : Nat, ForwardRule A.presentation (applicationGuard A.scalar A.least) c

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedForwardTargetsV1
