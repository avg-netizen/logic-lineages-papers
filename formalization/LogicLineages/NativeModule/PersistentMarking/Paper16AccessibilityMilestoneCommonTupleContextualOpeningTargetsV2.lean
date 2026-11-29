module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorRootTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedRawDispatchTargetsV1
/-! Open the original contextual computability case at its original address,
retaining source/edge facts and the actual earlier typed raw frame. -/
@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextualOpeningTargetsV2
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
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
open NumberedWindowInternalSparseRawTick (rootTest)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (constructorHead)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (ConstructorPrograms)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawInstallationTargetsV1 (typedStrictDualRaw)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextDispatchTargetsV1 (ConstructorFrameKind)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFrameTargetsV1 (frameWitness frameFields)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextMemberFramesTargetsV1 (pairedWith)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFocusTargetsV1 (typedFocus)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFramesTargetsV1 (typedConstructorFrames)
open Paper16AccessibilityMilestoneConstructorStepExtTargetsV1 (constructorExt)
open Paper16AccessibilityMilestoneConstructorStepRawCasesTargetsV1 (EdgeReports SourceFacts)
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headOther)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (StackPrograms)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)

def OpenOriginalContextualFrame : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W) (c : Nat)
    (P : StackPrograms) (Co Qr : ConstructorPrograms) (C0 W0 C : Program 3) (s : Settings)
    (L1 : Program 3) (leaf : Nat → Program 3) (Ann : Program 1) (rawBase base : Program 2) (rawT V T : Program 1),
    let old := typedStrictDualRaw C s leaf Ann rawBase base rawT V T
    let Own := ownRun (atomicRoot (root (leafAtAuxiliary leaf)))
      (fullLambdaFallback (headOther (typedConstructorFrames Ann)))
    P.head = constructorHead → A.least = guardedLeast (headerLeast L1) →
    A.raw = constructorExt S K C0 A.contextGuard A.typeGuard A.scalar W0 A.least (chosenH A.probes W) Qr old →
    ∀ (τ : Ty) (α : Type) (Γ : List (Formula α)) (ctx ty q w r src dst : OTerm α) (goal : Formula α),
      EdgeReports A c τ Γ ctx ty q w r src dst →
      SourceFacts A c P Co τ Γ (addressTerm ctx ty src) →
      D A.presentation c Γ (programGraph rootTest z ![q,w,r]) →
      (∀ (tag head arity slot : Nat) (kept : List Nat) (β : Type) (j : α → β)
        (Δ : List (Formula β)) (a child b : OTerm β),
        ConstructorFrameKind tag head arity slot kept → (∀ f ∈ Γ, f.relabel j ∈ Δ) →
        EdgeReports A c τ Δ (ctx.relabel j) (ty.relabel j) (q.relabel j) (w.relabel j)
          (r.relabel j) (src.relabel j) (dst.relabel j) →
        SourceFacts A c P Co τ Δ (addressTerm (ctx.relabel j) (ty.relabel j) (src.relabel j)) →
        D A.presentation c Δ (programGraph old (suc z)
          ![ctx.relabel j,ty.relabel j,q.relabel j,w.relabel j,r.relabel j]) →
        D A.presentation c Δ (bit (frameWitness tag) ![q.relabel j,w.relabel j,r.relabel j]) →
        D A.presentation c Δ (bit (frameFields head arity kept) ![q.relabel j,w.relabel j,r.relabel j]) →
        D A.presentation c Δ (programGraph (pairedWith (typedFocus Ann) slot) (rawCons a b)
          ![q.relabel j,w.relabel j,r.relabel j]) →
        D A.presentation c Δ (programGraph (frameSlot 1 1) child ![q.relabel j,w.relabel j,r.relabel j]) →
        D A.presentation c Δ (ltF child (w.relabel j)) →
        D A.presentation c Δ (bit Own ![a,child,b]) →
        D A.presentation c Δ (goal.relabel j)) → D A.presentation c Γ goal
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextualOpeningTargetsV2
