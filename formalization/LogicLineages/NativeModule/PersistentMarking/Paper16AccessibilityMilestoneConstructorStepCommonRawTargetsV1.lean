module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepDispatchTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepInstallationTargetsV1

/-! Frozen target (Fable G, 28 November 2026; source map
`verification/local-fable-continuation-2026-11-28/fableG/COMMON-RAW-SOURCE-MAP.md`): the field
`constructorStep` of `OpenRows` on the programs of the common tuple
(`verification/local-fable-continuation-2026-11-28/fableF/COMMON-TUPLE-INTERFACE.md`, version 1):

* constructor programs `commonConstructors A slotGuard C₀ extrasFuel` — the selection of the checked
  23-field contract with the Stat pair fuel as base fuel;
* raw program `constructorExt … (selectedConstructors A slotGuard (constantZero 2)) rawOld`,
  `rawOld = typedStrictDualRaw C s (withBetaLeaf Vb U (headFrontLeaf leaves)) Ann rawBase base rawT V T`;
* any stack with the two constructor equations (`validatedStack` and `admittedStack` have them).

`ConstructorStepOnCommonRaw` states the field body from the standing premises of the tuple and
EXACTLY FOUR named open premises: `SourceHeadCell`, `AbstractionRootCase`, `BottomRootCase`,
`ContextualCase`. Rule exhaustion, the five root rules Mark/Lower/Select/Copy/Stat, the neutral
reduction, the opening of the direct edge and the installation equations are discharged.

Not claimed: any of the four premises; the standing premises on the tuple; `constructorStep`. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepCommonRawTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH)
open NumberedWindowInternalLiteralBetaLeafProof (withBetaLeaf)
open Paper16AccessibilityMilestoneCarrierDownwardTargetsV2 (CarrierDownward)
open Paper16AccessibilityMilestoneCarrierShapeTargetsV2 (CarrierShapeCases)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (constructorArgument)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (constructorHead)
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (guardedChildLeast)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (ConstructorPrograms)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawInstallationTargetsV1 (typedStrictDualRaw)
open Paper16AccessibilityMilestoneConstructorRuleRowsNeutralTargetsV1 (ConstructorStep)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatWitnessFuelTargetsV1 (statPairFuel)
open Paper16AccessibilityMilestoneConstructorStepDispatchTargetsV1 (SourceHeadCell)
open Paper16AccessibilityMilestoneConstructorStepExtTargetsV1 (constructorExt)
open Paper16AccessibilityMilestoneConstructorStepRawCasesTargetsV1
  (AbstractionRootCase BottomRootCase ContextualCase)
open Paper16AccessibilityMilestoneSelectedProgramsTargetsV10
  (selectedConstructors selectedOrderedConstructors)
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headFrontLeaf)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (StackPrograms)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow CarrierTypingCases)
open Paper16AccessibilityMilestoneTypedRowsTargetsV2 (JoinedAt)

variable {S : Spine.Signature} {K : List Ty} {W : List ProbeTy}

/-- The constructor programs of the common tuple. -/
def commonConstructors (A : InstalledWindow S K W) (slotGuard C₀ : Program 3)
    (extrasFuel : Program 2) : ConstructorPrograms :=
  selectedOrderedConstructors A slotGuard (statPairFuel C₀ (fixed S K) K) extrasFuel

/-- The raw program of the common tuple over the typed raw loop with arbitrary leaves. -/
def commonRaw (A : InstalledWindow S K W) (slotGuard C₀ : Program 3) (C : Program 3)
    (s : Settings) (Vb : Program 1) (U : Program 2) (leaves : Nat → Program 3) (Ann : Program 1)
    (rawBase base : Program 2) (rawT V T : Program 1) : Program 5 :=
  constructorExt S K C₀ A.contextGuard A.typeGuard A.scalar slotGuard A.least (chosenH A.probes W)
    (selectedConstructors A slotGuard (ID1Completion.InternalAcceptance.constantZero 2))
    (typedStrictDualRaw C s (withBetaLeaf Vb U (headFrontLeaf leaves)) Ann rawBase base rawT V T)

def ConstructorStepOnCommonRaw : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (L₀ : Program 3) (U₀ : Program 2) (c : Nat) (win : Program 3) (P : StackPrograms)
    (slotGuard C₀ : Program 3) (extrasFuel : Program 2) (C : Program 3) (s : Settings)
    (Vb : Program 1) (U : Program 2) (leaves : Nat → Program 3) (Ann : Program 1)
    (rawBase base : Program 2) (rawT V T : Program 1),
    JoinedAt A L₀ U₀ c → CarrierShapeCases A c win → DecisionSourceUniverse.Closed K →
    CarrierTypingCases A c → CarrierDownward A c →
    P.head = constructorHead →
    P.argument = constructorArgument A.scalar (guardedChildLeast slotGuard A.least) (K.map encodeTy) →
    A.raw = commonRaw A slotGuard C₀ C s Vb U leaves Ann rawBase base rawT V T →
    SourceHeadCell A c P →
    AbstractionRootCase A c P (commonConstructors A slotGuard C₀ extrasFuel) →
    BottomRootCase A c P (commonConstructors A slotGuard C₀ extrasFuel) →
    ContextualCase A c P (commonConstructors A slotGuard C₀ extrasFuel) →
    ConstructorStep A c P (commonConstructors A slotGuard C₀ extrasFuel)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepCommonRawTargetsV1
