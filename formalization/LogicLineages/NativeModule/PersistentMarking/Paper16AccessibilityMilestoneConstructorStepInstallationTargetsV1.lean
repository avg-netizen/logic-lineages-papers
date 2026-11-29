module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepRawCasesTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSelectedProgramsTargetsV10
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedTargetsV1

/-! Frozen targets (Fable G, 28 November 2026; source map
`verification/local-fable-continuation-2026-11-28/fableG/INSTALLATION-SOURCE-MAP.md`): the program
equations `ConstructorInstallation` of the constructor rows are satisfiable in the order prescribed
by `verification/three-sol-continuation-2026-11-28/root/FINAL-WINDOW-INTEGRATION.md` ("Choose …
`Q.rank`/`base`/`extras` before building the raw guard. The guard reads no path-dependent `Q.below`
… then define `Q.below` from that same `A.path`").

* `FiveRootRawIgnoresBelow` — the five-root raw program does not depend on the `below` field of
  the constructor programs (so the raw program can be fixed before the path exists).
* `SelectedConstructorsInstallation` — for the constructor programs of the checked 23-field
  selection (`SelectedProgramsTargetsV10.selectedOrderedConstructors`, with the Stat pair fuel as
  base fuel): if the installed raw program is the five-root program built from the path-independent
  `selectedConstructors … (constantZero 2)`, all six equations hold.
* `SelectedStackEquations`, `AdmittedStackEquations` — both candidate stacks have the two stack
  equations.

Not claimed: that an installed window with this raw program exists (its calibration and the
other rows on it are the common tuple's obligations); any `OpenRows` field. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepInstallationTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (constructorArgument)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (constructorHead)
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (guardedChildLeast)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (ConstructorPrograms)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatWitnessFuelTargetsV1 (statPairFuel)
open Paper16AccessibilityMilestoneConstructorStepRawCasesTargetsV1 (fiveRootRaw ConstructorInstallation)
open Paper16AccessibilityMilestoneSelectedProgramsTargetsV10
  (selectedStack selectedConstructors selectedOrderedConstructors)
open Paper16AccessibilityMilestoneStructuralStackAdmittedTargetsV1 (admittedStack)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (StackPrograms)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)

variable {S : Spine.Signature} {K : List Ty} {W : List ProbeTy}

/-- The same coordinate readers with another `below` program. -/
def withBelow (Q : ConstructorPrograms) (b : Program 2) : ConstructorPrograms :=
  { Q with below := b }

def FiveRootRawIgnoresBelow : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (C W₀ : Program 3) (Q : ConstructorPrograms) (b : Program 2) (oldRaw : Program 5),
    fiveRootRaw A C W₀ (withBelow Q b) oldRaw = fiveRootRaw A C W₀ Q oldRaw

def SelectedConstructorsInstallation : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (P : StackPrograms) (C slotGuard : Program 3) (extrasFuel : Program 2) (oldRaw : Program 5),
    P.head = constructorHead →
    P.argument = constructorArgument A.scalar (guardedChildLeast slotGuard A.least) (K.map encodeTy) →
    A.raw = fiveRootRaw A C slotGuard
      (selectedConstructors A slotGuard (ID1Completion.InternalAcceptance.constantZero 2)) oldRaw →
    ConstructorInstallation A P
      (selectedOrderedConstructors A slotGuard (statPairFuel C (fixed S K) K) extrasFuel)
      C slotGuard oldRaw extrasFuel

def SelectedStackEquations : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (slotGuard : Program 3) (seed : Program 2),
    (selectedStack A slotGuard seed).head = constructorHead ∧
    (selectedStack A slotGuard seed).argument =
      constructorArgument A.scalar (guardedChildLeast slotGuard A.least) (K.map encodeTy)

def AdmittedStackEquations : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (slotGuard : Program 3) (seed : Program 2),
    (admittedStack A.scalar A.contextGuard A.least seed constructorHead
      (constructorArgument A.scalar (guardedChildLeast slotGuard A.least) (K.map encodeTy))).head =
        constructorHead ∧
    (admittedStack A.scalar A.contextGuard A.least seed constructorHead
      (constructorArgument A.scalar (guardedChildLeast slotGuard A.least) (K.map encodeTy))).argument =
        constructorArgument A.scalar (guardedChildLeast slotGuard A.least) (K.map encodeTy)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepInstallationTargetsV1
