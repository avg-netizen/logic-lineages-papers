module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFAbsAbstractionTargetsV1

/-! The original abstraction root consumes typed physical geometry and its beta instances. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFAbsCaseTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open ID1Completion.SourcePresentation (sourceBody)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalNeutralFactsTargets (D)
open NumberedWindowOriginalComputabilityFormulaTargets (formulaType)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (ConstructorPrograms)
open Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelTargetsV2 (rawRootAt)
open Paper16AccessibilityMilestoneConstructorStepRawCasesTargetsV1 (AbstractionRootCase EdgeReports SourceFacts)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (StackPrograms)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)
open Paper16AccessibilityMilestoneTypedRowsTargetsV2 (GroundNotLambda InstancesComputable JoinedAt LambdaReducts)
open Paper16AccessibilityMilestoneWrappedJoinedFAbsGeometryTargetsV1 (FAbsRootGeometry)

variable {S : Spine.Signature} {K : List Ty} {W : List ProbeTy}

def FAbsRootGeometryAt (A : InstalledWindow S K W) (c : Nat) (Va : Program 1) : Prop :=
  ∀ (τ : Ty) (α : Type) (Γ : List (Formula α)) (ctx ty q w r src dst : OTerm α) (goal : Formula α),
    let B := sourceBody A.presentation c
    EdgeReports A c τ Γ ctx ty q w r src dst →
    D A.presentation c Γ (programGraph (rawRootAt 5 0) (suc z) ![ctx,ty,q,w,r]) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β))
      (f dom cod label bs es raisedBs raisedEs fullEs old lifted whole binder : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      FAbsRootGeometry Va B Δ (ctx.relabel j) (ty.relabel j) (q.relabel j) (r.relabel j) (dst.relabel j)
        f dom cod label bs es raisedBs raisedEs fullEs old lifted whole binder →
      D A.presentation c Δ (goal.relabel j)) →
    D A.presentation c Γ goal

def FAbsRootInstancesAt (A : InstalledWindow S K W) (L₀ : Program 3) (U : Program 2)
    (c : Nat) (P : StackPrograms) (Qc : ConstructorPrograms) (Va : Program 1) : Prop :=
  ∀ (σ ρ : Ty), (.arrow σ ρ : Ty) ∈ K → ∀ (α : Type) (Γ : List (Formula α))
    (ctx ty q w r src dst f dom cod label bs es raisedBs raisedEs fullEs old lifted whole binder : OTerm α),
    EdgeReports A c (.arrow σ ρ) Γ ctx ty q w r src dst →
    SourceFacts A c P Qc (.arrow σ ρ) Γ (addressTerm ctx ty src) →
    FAbsRootGeometry Va (sourceBody A.presentation c) Γ ctx ty q r dst f dom cod label
      bs es raisedBs raisedEs fullEs old lifted whole binder →
    InstancesComputable A L₀ U c (formulaType σ) (formulaType ρ) Γ (addressTerm ctx ty dst)

def FAbsCaseFromGeometry : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (L₀ : Program 3) (U : Program 2) (c : Nat) (P : StackPrograms) (Qc : ConstructorPrograms) (Va : Program 1),
    GroundNotLambda A c → JoinedAt A L₀ U c → LambdaReducts A L₀ U c →
    FAbsRootGeometryAt A c Va → FAbsRootInstancesAt A L₀ U c P Qc Va →
    AbstractionRootCase A c P Qc

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFAbsCaseTargetsV1
