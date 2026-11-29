module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextualOpeningTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextReductTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierDownwardTargetsV2
/-! Final original contextual consumer. Its sole comparison supplier sees the
real guarded typed frame and exact original source/edge hypotheses. -/
@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextualCaseTargetsV2
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH)
open NumberedWindowInternalLiteralAtomicLeastGuardProof (guardedLeast)
open NumberedWindowInternalLiteralHeaderLeastGuardProof (headerLeast)
open NumberedWindowInternalLiteralAtomicTickNumericProof (atomicRoot)
open NumberedWindowInternalLiteralAuxRootLeaf (leafAtAuxiliary)
open NumberedWindowInternalLiteralLambdaContextOwnRunProof (fullLambdaFallback)
open NumberedWindowInternalLiteralRootDispatchNumericProof (root)
open NumberedWindowInternalLiteralRootDispatchOpenProof (bit)
open NumberedWindowInternalNeutralFactsTargets (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot)
open NumberedWindowInternalSparseRawRun (ownRun)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (ConstructorPrograms)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawInstallationTargetsV1 (typedStrictDualRaw)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextDispatchTargetsV1 (ConstructorFrameKind)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFrameTargetsV1 (frameWitness frameFields)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextMemberFramesTargetsV1 (pairedWith)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFocusTargetsV1 (typedFocus)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFramesTargetsV1 (typedConstructorFrames)
open Paper16AccessibilityMilestoneConstructorStepExtTargetsV1 (constructorExt)
open Paper16AccessibilityMilestoneConstructorStepRawCasesTargetsV1 (EdgeReports SourceFacts ConstructorInstallation ContextualCase)
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (guardedChildLeast)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (Accepted)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextReductTargetsV2 (constructorContextCheck)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatWitnessFuelTargetsV1 (statPairFuel)
open Paper16AccessibilityMilestoneCarrierDownwardTargetsV2 (CarrierDownward)
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headOther)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (StackPrograms)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow CarrierTypingCases)
open NumberedWindowInternalDirectCoreTargets (dCore)
open NumberedWindowInternalLiteralCount (permutation)

variable {S : Spine.Signature} {K : List Ty} {W : List ProbeTy}

def OriginalTypedFrameComparisonAt (A : InstalledWindow S K W) (c : Nat) (P : StackPrograms)
    (Co : ConstructorPrograms) (slot : Program 3) (bf ef : Program 2)
    (old : Program 5) (Own : Program 3) (Ann : Program 1) : Prop :=
  ∀ (τ : Ty), τ ∈ K → ∀ (α : Type) (Γ : List (Formula α))
    (ctx ty q w r src dst : OTerm α) (tag head arity place : Nat) (kept : List Nat) (a child b : OTerm α),
    ConstructorFrameKind tag head arity place kept →
    EdgeReports A c τ Γ ctx ty q w r src dst → SourceFacts A c P Co τ Γ (addressTerm ctx ty src) →
    D A.presentation c Γ (programGraph old (suc z) ![ctx,ty,q,w,r]) →
    D A.presentation c Γ (bit (frameWitness tag) ![q,w,r]) →
    D A.presentation c Γ (bit (frameFields head arity kept) ![q,w,r]) →
    D A.presentation c Γ (programGraph (pairedWith (typedFocus Ann) place) (rawCons a b) ![q,w,r]) →
    D A.presentation c Γ (programGraph (frameSlot 1 1) child ![q,w,r]) →
    D A.presentation c Γ (ltF child w) → D A.presentation c Γ (bit Own ![a,child,b]) →
    D A.presentation c Γ (Accepted
      (constructorContextCheck (dCore A.scalar A.path permutation) A.scalar slot
        (K.map NumberedWindowArithmeticTyCode.encodeTy) Co bf ef)
      (addressTerm ctx ty dst) (addressTerm ctx ty src))

def OriginalContextualCaseFromFrames : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W) (c : Nat)
    (P : StackPrograms) (Co Qr : ConstructorPrograms) (C0 W0 C : Program 3) (s : Settings)
    (L1 : Program 3) (leaf : Nat → Program 3) (Ann : Program 1) (rawBase base : Program 2) (rawT V T : Program 1)
    (extrasFuel : Program 2),
    let old := typedStrictDualRaw C s leaf Ann rawBase base rawT V T
    let Own := ownRun (atomicRoot (root (leafAtAuxiliary leaf)))
      (fullLambdaFallback (headOther (typedConstructorFrames Ann)))
    let slot := guardedChildLeast W0 A.least
    let bf := statPairFuel C0 (fixed S K) K
    A.least = guardedLeast (headerLeast L1) →
    A.raw = constructorExt S K C0 A.contextGuard A.typeGuard A.scalar W0 A.least (chosenH A.probes W) Qr old →
    CarrierTypingCases A c → CarrierDownward A c → ConstructorInstallation A P Co C0 W0 old extrasFuel →
    OriginalTypedFrameComparisonAt A c P Co slot bf extrasFuel old Own Ann → ContextualCase A c P Co
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextualCaseTargetsV2
