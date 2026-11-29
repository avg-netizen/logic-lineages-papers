module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorRawTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepInstallationTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepDispatchTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneTypeFrontWindowTargetsV2

/-! Constructor installation and the actual source/bottom root cases. The
source-head continuation explicitly admits the same renamings and context
extensions as the original RawDispatch and ConstructorHeadReport interfaces.
No SourceHeadCellV1 premise or source-body transport is assumed. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorRootTargetsV1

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
open NumberedWindowInternalLiteralAtomicLeastGuardProof (guardedLeast)
open NumberedWindowInternalLiteralHeaderLeastGuardProof (headerLeast)
open NumberedWindowInternalLiteralNormalizedAuxSyntaxProof (unitAuxSyntax)
open NumberedWindowInternalLiteralStrictMeasuredScratchProof (measuredStrictCover)
open NumberedWindowInternalNeutralFactsTargets (D atom)
open NumberedWindowInternalSparseFieldCell (cellHead)
open Paper16AccessibilityMilestoneCommonTupleConstructorRawTargetsV2 (constructorProgramsAt)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (constructorArgument)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (constructorHead)
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (guardedChildLeast)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (ConstructorPrograms)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawInstallationTargetsV1 (typedStrictDualRaw)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatWitnessFuelTargetsV1 (statPairFuel)
open Paper16AccessibilityMilestoneConstructorStepExtTargetsV1 (constructorExt)
open Paper16AccessibilityMilestoneConstructorStepRawCasesTargetsV1 (ConstructorInstallation BottomRootCase)
open Paper16AccessibilityMilestoneSelectedProgramsTargetsV10 (selectedOrderedConstructors)
open Paper16AccessibilityMilestoneStructuralStackAdmittedTargetsV1 (admittedStack)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (StackPrograms carrierOn)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)
open Paper16AccessibilityMilestoneTypeFrontWindowTargetsV2 (StoredTypeLeaf)

variable {S : Spine.Signature} {K : List Ty} {W : List ProbeTy}

def ActualConstructorInstallation : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (C slotGuard : Program 3) (oldRaw : Program 5),
    A.raw = constructorExt S K C A.contextGuard A.typeGuard A.scalar slotGuard A.least
      (chosenH A.probes W) (constructorProgramsAt S K A.scalar slotGuard A.least) oldRaw →
    ∀ (seed extrasFuel : Program 2),
      ConstructorInstallation A
        (admittedStack A.scalar A.contextGuard A.least seed constructorHead
          (constructorArgument A.scalar (guardedChildLeast slotGuard A.least)
            (K.map NumberedWindowArithmeticTyCode.encodeTy)))
        (selectedOrderedConstructors A slotGuard
          (statPairFuel C (NumberedWindowArithmeticScalarTargets.fixed S K) K) extrasFuel)
        C slotGuard oldRaw extrasFuel

def SourceHeadCellCases (A : InstalledWindow S K W) (c : Nat) (P : StackPrograms) : Prop :=
  ∀ (α : Type) (Γ : List (Formula α)) (ctx ty q src : OTerm α) (goal : Formula α),
    D A.presentation c Γ (carrierOn A c (addressTerm ctx ty src)) →
    D A.presentation c Γ (atom P.head (addressTerm ctx ty src)) →
    D A.presentation c Γ (programGraph A.least (suc src) ![ctx,ty,q]) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (h : Nat),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) → h = 4 ∨ h = 5 →
      D A.presentation c Δ (programGraph cellHead (numeral h) ![q.relabel j]) →
      D A.presentation c Δ (goal.relabel j)) →
    D A.presentation c Γ goal

def HeaderSourceHeadCellCases : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (c : Nat) (P : StackPrograms) (L₁ : Program 3),
    P.head = constructorHead → A.least = guardedLeast (headerLeast L₁) →
    SourceHeadCellCases A c P

def HeaderBottomRootCase : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (c : Nat) (P : StackPrograms) (Q Qr : ConstructorPrograms) (C₀ W₀ L₁ : Program 3)
    (s : Settings) (base : Program 2) (Tg V TV baseM Ann : Program 1) (leaf : Nat → Program 3),
    A.raw = constructorExt S K C₀ A.contextGuard A.typeGuard A.scalar W₀ A.least
      (chosenH A.probes W) Qr
      (typedStrictDualRaw (measuredStrictCover V TV baseM) s leaf Ann
        base base Tg (unitAuxSyntax V TV) Tg) →
    A.least = guardedLeast (headerLeast L₁) → StoredTypeLeaf 3 1 base →
    BottomRootCase A c P Q

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorRootTargetsV1
