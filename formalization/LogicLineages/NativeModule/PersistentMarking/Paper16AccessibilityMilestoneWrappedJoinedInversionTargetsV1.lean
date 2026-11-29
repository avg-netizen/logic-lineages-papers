module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedForwardTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralFunctionGuardInversionProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralConcreteStrictMeasuredInversionProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathSuccessfulAdvanceTargets

/-! Same-body inversion of an accepted application, conditional on the
raw child reattachment that the root wrappers do not provide.
`ChildRawReattachment` relates only a genuine parent's physical call,
frame fields, and extracted child raw call. It asserts no direct edge,
inherited application, computability, or arithmetic inversion. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedInversionTargetsV1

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
open NumberedWindowInternalSparseApplicationFrontend (applicationGuard)
open NumberedWindowInternalSparseCanonicalAddressThinDefinitions (addressScalar)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (ConstructorPrograms)
open Paper16AccessibilityMilestoneConstructorStepExtTargetsV1 (constructorExt)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)

open NumberedWindowInternalLiteralBetaApplicationComputabilityProof (BetaApplicationCases)
open NumberedWindowInternalLiteralBetaLeafProof (withBetaLeaf)
open NumberedWindowInternalLiteralConcreteStrictMeasuredInversionProof (InstalledNeutralInversion)
open NumberedWindowInternalLiteralFunctionGuardInversionProof (Parts)
open NumberedWindowInternalLiteralHopCarrier (rawWithTarget)
open NumberedWindowInternalLiteralNormalizedAuxSyntaxProof (unitAuxSyntax)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparsePathSuccessfulAdvanceTargets (hopCalls)
open Paper16AccessibilityMilestoneTypedRowsTargetsV2 (windowHop)
open Paper16AccessibilityMilestoneWrappedJoinedForwardTargetsV1 (RawFunctionExtension)
open NumberedWindowInternalAtomicRefinement (bottomSource)

/-- The open raw condition at an actual function-context child. -/
def ChildRawReattachment (old wrapped : Program 5) : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx ty q w r d e f a child d' e' g a' : OTerm α),
    D B Γ (programGraph wrapped (suc z) ![ctx,ty,q,w,r]) →
    Parts B Γ q w r d e f a child d' e' g a' →
    D B Γ (programGraph old (suc z) ![ctx,rawCons d e,f,child,g]) →
    D B Γ (programGraph wrapped (suc z) ![ctx,rawCons d e,f,child,g])

/-- Erasure of one callback, retaining the target guard, its certificate, its
context and result fiber, and both selected least outputs. -/
def EraseConstructorHopCalls : Prop :=
  ∀ (i cv tv : Program 1) (L : Program 3) (old wrapped : Program 5),
    RawFunctionExtension old wrapped →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
      (ctx ty src cert dst q w r : OTerm α),
      D B Γ (hopCalls (rawWithTarget i cv tv wrapped L) L ctx ty src cert dst q w r) →
      D B Γ (hopCalls (rawWithTarget i cv tv old L) L ctx ty src cert dst q w r)

def NeutralInversionFromChildReattachment : Prop :=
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
    ChildRawReattachment old A.raw →
    A.least = memoFilteredLeast C Base s →
    A.scalar = finiteScalar (addressScalar A.contextGuard A.typeGuard Q A.least) (finiteCodes P) →
    CanReverse Base → WindowEndpoints Q E → Preserves E L₀ → MemoSelectedReports C s Base →
    OpenRankTypeGuards P Tg A.typeGuard →
    ∀ c : Nat, InstalledNeutralInversion A.presentation (applicationGuard A.scalar A.least) (windowHop A) c

def BetaCasesFromChildReattachment : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (P : List ProbeTy) (A : InstalledWindow S K P)
    (s : Settings) (X base U : Program 2) (T V baseM : Program 1) (leaves : Nat → Program 3)
    (other W₀ : Program 3) (Qc : ConstructorPrograms),
    let Tg := selectedBiAuxType s T A.typeGuard
    let C := measuredStrictCover V A.typeGuard baseM
    let Q := joinedAuxiliaryWindow s base Tg V A.typeGuard baseM
    let Base := joinedBiAuxBase s X base Tg V A.typeGuard baseM
    let E := recursiveTypedMemo Base
    let L₀ := packedLeastOn C E s
    let leaf := withBetaLeaf (unitAuxSyntax V A.typeGuard) U leaves
    let old := selectedJoinedRaw s base Tg V A.typeGuard baseM leaf other
    A.raw = constructorExt S K C A.contextGuard A.typeGuard A.scalar W₀ A.least
      (chosenH A.probes P) Qc old →
    ChildRawReattachment old A.raw →
    A.least = memoFilteredLeast C Base s →
    A.scalar = finiteScalar (addressScalar A.contextGuard A.typeGuard Q A.least) (finiteCodes P) →
    CanReverse Base → WindowEndpoints Q E → Preserves E L₀ → MemoSelectedReports C s Base →
    OpenRankTypeGuards P Tg A.typeGuard →
    ∀ c : Nat, BetaApplicationCases A.presentation (applicationGuard A.scalar A.least)
      (windowHop A) L₀ A.least A.scalar bottomSource U c

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedInversionTargetsV1
