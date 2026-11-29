module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepExtTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedRawWrappedCasesTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawInstallationTargetsV1

/-! Frozen targets (Fable G, 28 November 2026; source map
`verification/local-fable-continuation-2026-11-28/fableG/DISPATCH-SOURCE-MAP.md`): rule exhaustion
(`RawDispatch`, the first open premise of `ConstructorStepOnInstalledRaw`) on the raw program of
the common tuple, `constructorExt … (typedStrictDualRaw C s (withBetaLeaf Vb U (headFrontLeaf
leaves)) Ann rawBase base rawT V T)`, for arbitrary leaf programs `leaves`.

Printed (`ordinals.tex`, proof of `lem:arithmetic-accessibility`): "These exhaust the rules."

* `SourceHeadCell` — NAMED OPEN PREMISE on the tuple's least program: a raw term whose least
  representative is the stored class of a constructor address has head cell 4 or 5.
* `RawDispatchOnTypedLoop` — `RawDispatch A c P Q` from the raw equation and `SourceHeadCell`.

Not claimed: `SourceHeadCell`; the three case premises; `constructorStep`. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepDispatchTargetsV1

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

/-- OPEN PREMISE. The head cell of a raw term in the class of a constructor address. -/
def SourceHeadCell (A : InstalledWindow S K W) (c : Nat) (P : StackPrograms) : Prop :=
  ∀ (α : Type) (Γ : List (Formula α)) (ctx ty q src : OTerm α) (goal : Formula α),
    D A.presentation c Γ (carrierOn A c (addressTerm ctx ty src)) →
    D A.presentation c Γ (atom P.head (addressTerm ctx ty src)) →
    D A.presentation c Γ (programGraph A.least (suc src) ![ctx,ty,q]) →
    (∀ h : Nat, h = 4 ∨ h = 5 →
      D A.presentation c Γ (programGraph cellHead (numeral h) ![q]) →
      D A.presentation c Γ goal) →
    D A.presentation c Γ goal

/-- Rule exhaustion on the typed raw loop under the constructor extension. -/
def RawDispatchOnTypedLoop : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W) (c : Nat)
    (P : StackPrograms) (Q : ConstructorPrograms) (C₀ W₀ : Program 3) (Qr : ConstructorPrograms)
    (C : Program 3) (s : Settings) (Vb : Program 1) (U : Program 2) (leaves : Nat → Program 3)
    (Ann : Program 1) (rawBase base : Program 2) (rawT V T : Program 1),
    A.raw = constructorExt S K C₀ A.contextGuard A.typeGuard A.scalar W₀ A.least
      (chosenH A.probes W) Qr
      (typedStrictDualRaw C s (withBetaLeaf Vb U (headFrontLeaf leaves)) Ann rawBase base rawT V T) →
    SourceHeadCell A c P → RawDispatch A c P Q

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepDispatchTargetsV1
