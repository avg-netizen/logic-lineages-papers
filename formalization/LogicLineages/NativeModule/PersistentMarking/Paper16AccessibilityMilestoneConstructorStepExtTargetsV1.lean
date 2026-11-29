module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepRawCasesTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsGuardedRawTargetsV1

/-! Frozen targets (Fable G, 28 November 2026; source map
`verification/local-fable-continuation-2026-11-28/fableG/EXT-SOURCE-MAP.md`): the constructor
extension `ext` of the common tuple's raw program, as a function of programs that do not read the
installed window, with the contract requested in
`verification/local-fable-continuation-2026-11-28/fableF/COMMON-TUPLE-INTERFACE.md` §3.

`constructorExt S K C cv tv i W₀ L H Q raw` is the Stat wrapper (child path restricted to the
four-root program) around the Select wrapper around the Mark/Lower/Copy wrappers around `raw`.

* `ExtIsFiveRootRaw` — it is `fiveRootRaw` at the window's own programs.
* `ExtErase` — acceptance of `ext raw` gives acceptance of `raw` (any body, any context).
* `ExtIntroAwayFromRoots` — acceptance of `raw` with the five guarded root tests rejected gives
  acceptance of `ext raw`.
* `ExtIntroNonRoot`, `ExtIntroOtherRoot` — the two ways the five tests are rejected: a witness
  that is not a root witness; a root witness whose payload has a tag other than 0,1,2,3,4
  (abstraction creation 5, beta 6, bottom 7).

Not claimed: the numerical calibration of `ext raw` (`ActualRawCalibration`), which is the
composition of the checked calibrations of the three wrappers and is not stated here; any case of
`constructorStep`. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepExtTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open SourceComputabilityFormulaSupportProof (numeral)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot)
open NumberedWindowInternalSparseRawTick (rootTest)
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (guardedChildLeast)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (ConstructorPrograms)
open Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelTargetsV2 (rawRootAt)
open Paper16AccessibilityMilestoneConstructorRuleRowsFourRootsTargetsV1 (fourHeadRaw)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatChildPathTargetsV1 (statChildPath)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatRawTargetsV1 (compiledStat statRaw)
open Paper16AccessibilityMilestoneConstructorStepRawCasesTargetsV1 (fiveRootRaw)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)

/-- The constructor extension of a raw program. No argument reads an installed window. -/
def constructorExt (S : Spine.Signature) (K : List Ty) (C : Program 3) (cv tv i : Program 1)
    (W₀ L : Program 3) (H : Program 2) (Q : ConstructorPrograms) (raw : Program 5) : Program 5 :=
  statRaw cv tv
    (compiledStat S K C i W₀ L
      (statChildPath i cv tv (fourHeadRaw cv tv i L (guardedChildLeast W₀ L) K H Q raw) L)
      permutation Q)
    (fourHeadRaw cv tv i L (guardedChildLeast W₀ L) K H Q raw)

def ExtIsFiveRootRaw : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (C W₀ : Program 3) (Q : ConstructorPrograms) (oldRaw : Program 5),
    fiveRootRaw A C W₀ Q oldRaw =
      constructorExt S K C A.contextGuard A.typeGuard A.scalar W₀ A.least (chosenH A.probes W) Q oldRaw

def ExtErase : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (C : Program 3) (cv tv i : Program 1) (W₀ L : Program 3)
    (H : Program 2) (Q : ConstructorPrograms) (raw : Program 5)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx ty q w r : OTerm α),
    Nonempty (Derivation B Γ (programGraph (constructorExt S K C cv tv i W₀ L H Q raw) (suc z)
      ![ctx,ty,q,w,r])) →
    Nonempty (Derivation B Γ (programGraph raw (suc z) ![ctx,ty,q,w,r]))

def ExtIntroAwayFromRoots : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (C : Program 3) (cv tv i : Program 1) (W₀ L : Program 3)
    (H : Program 2) (Q : ConstructorPrograms) (raw : Program 5)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx ty q w r : OTerm α),
    Nonempty (Derivation B Γ (programGraph raw (suc z) ![ctx,ty,q,w,r])) →
    Nonempty (Derivation B Γ (programGraph (rawRootAt 0 1) z ![ctx,ty,q,w,r])) →
    Nonempty (Derivation B Γ (programGraph (rawRootAt 1 0) z ![ctx,ty,q,w,r])) →
    Nonempty (Derivation B Γ (programGraph (rawRootAt 2 3) z ![ctx,ty,q,w,r])) →
    Nonempty (Derivation B Γ (programGraph (rawRootAt 3 0) z ![ctx,ty,q,w,r])) →
    Nonempty (Derivation B Γ (programGraph (rawRootAt 4 1) z ![ctx,ty,q,w,r])) →
    Nonempty (Derivation B Γ (programGraph (constructorExt S K C cv tv i W₀ L H Q raw) (suc z)
      ![ctx,ty,q,w,r]))

def ExtIntroNonRoot : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (C : Program 3) (cv tv i : Program 1) (W₀ L : Program 3)
    (H : Program 2) (Q : ConstructorPrograms) (raw : Program 5)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx ty q w r : OTerm α),
    Nonempty (Derivation B Γ (programGraph raw (suc z) ![ctx,ty,q,w,r])) →
    Nonempty (Derivation B Γ (programGraph rootTest z ![q,w,r])) →
    Nonempty (Derivation B Γ (programGraph (constructorExt S K C cv tv i W₀ L H Q raw) (suc z)
      ![ctx,ty,q,w,r]))

def ExtIntroOtherRoot : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (C : Program 3) (cv tv i : Program 1) (W₀ L : Program 3)
    (H : Program 2) (Q : ConstructorPrograms) (raw : Program 5)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx ty q w r : OTerm α)
    (tag : Nat) (payload : OTerm α) (fields : List (OTerm α)),
    4 < tag →
    Nonempty (Derivation B Γ (programGraph raw (suc z) ![ctx,ty,q,w,r])) →
    Nonempty (Derivation B Γ (programGraph (frameSlot 0 1) payload ![q,w,r])) →
    Nonempty (Derivation B Γ (eqn payload (rawCons (numeral tag) (packedBody fields)))) →
    Nonempty (Derivation B Γ (programGraph (constructorExt S K C cv tv i W₀ L H Q raw) (suc z)
      ![ctx,ty,q,w,r]))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepExtTargetsV1
