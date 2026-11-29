module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneLambdaInvariantTargetsV2
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseApplicationOutputCoreDefinitions
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralBetaLeafProof

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramTargetsV3

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptance (conjunction constantZero)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowComputabilityFormulaTargets (accepts)
open NumberedWindowInternalNeutralFactsTargets (D atom direct)
open NumberedWindowInternalLiteralNeutralAtomProof (neutralSource)
open NumberedWindowInternalProbeTargets (typedAt)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH)
open NumberedWindowInternalFreshProbeParsedEmitter (rawContext rawDomain rawCodomain rawLeast)
open NumberedWindowInternalFreshProbeDispatchProgram (literal predOne)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowGuardedGraphTargets (atSlot)
open NumberedWindowInternalSparseApplicationOutputCore (seed outputAddress)
open NumberedWindowInternalLiteralBetaLeafProof (instanceAt)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (carrierOn)
open Paper16AccessibilityMilestoneTypedRowsTargetsV2 (windowApp windowHop)
open Paper16AccessibilityMilestoneLambdaInvariantTargetsV2 (betaTarget)

variable {S : Spine.Signature} {K : List Ty} {W : List ProbeTy}

def applicationTape : Fin 6 → Program 3 :=
  ![atSlot rawContext 0,atSlot rawDomain 0,atSlot rawCodomain 0,
    atSlot rawLeast 0,atSlot rawLeast 1,.projection 2]

/-- The original raw application seed on the addressed operands `[x,u,w]`. -/
def applicationSeed : Program 3 := .composition seed applicationTape

/-- Propose the original packed address selected for the application. The
guarded application call below checks that the selection really succeeded. -/
def applicationAddress (L : Program 3) : Program 3 :=
  .composition (outputAddress L) applicationTape

/-- Discharge the binder in the literal application seed. The installed
singleton program observes only the actual argument and lambda body fields. -/
def rawInstance (U : Program 2) : Program 3 :=
  .composition predOne
    ![.composition (instanceAt U) ![applicationSeed,constantZero 3,constantZero 3] ]

/-- Original root selector (tag 0, one field) around rule 6 (arity 0). -/
def rawBetaWitness : Program 3 :=
  let nilCode := constantZero 3
  let payload := consOf (literal 3 6) nilCode
  consOf nilCode (consOf payload nilCode)

/-- The tag-6 raw root certificate, wrapped in the original edge and one-hop
envelopes. The proposed least of the target is the third address field of `w`. -/
def betaCertificate (U : Program 2) : Program 3 :=
  let nilCode := constantZero 3
  let edge := consOf (literal 3 1)
    (consOf applicationSeed (consOf (rawInstance U) (consOf rawBetaWitness nilCode)))
  consOf (literal 3 2) (consOf (atSlot rawLeast 2) (consOf edge nilCode))

def applicationCheck (p L : Program 3) : Program 3 :=
  .composition p ![.projection 0,.projection 1,applicationAddress L]

def hopCheck (h L : Program 3) (U : Program 2) : Program 3 :=
  .composition h ![applicationAddress L,betaCertificate U,.projection 2]

/-- Candidate program for the beta target of the literal least operands.
It accepts only if the guarded application and the physical beta hop
both accept, on the selected intermediate address. -/
def betaProgram (A : InstalledWindow S K W) (U : Program 2) : Program 3 :=
  conjunction (applicationCheck (windowApp A) A.least) (hopCheck (windowHop A) A.least U)

/-- Eliminate the executable beta graph, retaining the two successful
physical checks in the same open arithmetic context. -/
def PhysicalRows (A : InstalledWindow S K W) (U : Program 2) (c : Nat) : Prop :=
  ∀ (α : Type) (Γ : List (Formula α)) (x u w : OTerm α) (goal : Formula α),
    D A.presentation c Γ (betaTarget (betaProgram A U) x u w) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (t : OTerm β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) →
      D A.presentation c Δ (accepts (windowApp A) (x.relabel j) (u.relabel j) t) →
      D A.presentation c Δ (direct A.presentation (windowHop A) c t (w.relabel j)) →
      D A.presentation c Δ (goal.relabel j)) →
    D A.presentation c Γ goal

/-- The frozen `LambdaInvariantRows.targetTyped` field at `betaProgram A U`. -/
def TargetTyped (A : InstalledWindow S K W) (U : Program 2) (c : Nat) : Prop :=
  ∀ (σ τ : LogicLineages.OrdinalComparison.Source.Ty) (α : Type)
      (Γ : List (Formula α)) (x u w : OTerm α),
    D A.presentation c Γ (carrierOn A c x) →
    D A.presentation c Γ (typedAt (chosenH A.probes W) (.arrow σ τ) x) →
    D A.presentation c Γ (atom neutralSource x).not →
    D A.presentation c Γ (betaTarget (betaProgram A U) x u w) →
    D A.presentation c Γ (carrierOn A c w) ∧
      D A.presentation c Γ (typedAt (chosenH A.probes W) τ w)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramTargetsV3
