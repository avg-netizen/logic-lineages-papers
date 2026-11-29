module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFrameTargetsV1
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionDefinitions
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListCodecSupportProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseAddressPositiveOpenTargets

/-! Admission of the whole addressed environment, with each source
prefix type matched by the corresponding replacement at the target. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedFrameTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch conjunction constantZero)
open ID1Completion.InternalEqualityTest (equalityTest predecessor)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open ID1Completion.InternalRawListRecursion (listRec recGraph)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalChosenAuxMeasureCombine (callOne)
open NumberedWindowInternalCoverAuxApplicationsTargets (binary)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalFreshProbeParsedEmitter (rawContext rawResult)
open NumberedWindowInternalSparseAddressPositiveOpenTargets (addressReport)
open NumberedWindowInternalSparseFieldCell (cellGood cellHead cellTail)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalSparsePathEnvelope (applyUnary)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackFrameTargetsV1 (frameSource frameDestination frameContents)

def entryField (field : Program 1) : Program 3 := callOne field (.projection 0)
def entryType : Program 3 := entryField cellHead
def entryArg : Program 3 := entryField cellTail

/-- Step tape is [entry, already checked tail source plus one, fixed destination]. -/
def typedFrameEntry (scalar : Program 1) : Program 3 :=
  conjunction (entryField cellGood) (conjunction (callOne scalar entryArg)
    (conjunction (binary equalityTest (callOne rawContext entryArg) (.projection 2))
      (binary equalityTest (callOne rawResult entryArg) entryType)))

def typedFrameStep (scalar : Program 1) : Program 3 :=
  branch (.projection 1) (constantZero 3)
    (branch (typedFrameEntry scalar) (constantZero 3)
      (callOne .succ (consOf entryType (callOne predecessor (.projection 1)))))

def typedFrameFold (scalar : Program 1) : Program 2 :=
  listRec .succ (typedFrameStep scalar)

def frameParser : Program 2 := callOne parser (.projection 0)

def frameSourceFromEntries (scalar : Program 1) : Program 2 :=
  branch frameParser (constantZero 2)
    (.composition (typedFrameFold scalar) ![callOne predecessor frameParser,.projection 1])

def checkedFrame (scalar : Program 1) : Program 1 :=
  binary equalityTest (binary (frameSourceFromEntries scalar) frameContents frameDestination)
    (applyUnary .succ frameSource)

def TypedFrameEntryRows : Prop :=
  ∀ (scalar : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ty arg tailResult dst actualCtx actualTy raw : OTerm α),
    Nonempty (Derivation B Γ (addressReport arg actualCtx actualTy raw)) →
    (G B Γ (typedFrameEntry scalar) (suc z) ![rawCons ty arg,tailResult,dst] ↔
      G B Γ scalar (suc z) ![arg] ∧
      Nonempty (Derivation B Γ (eqn actualCtx dst)) ∧
      Nonempty (Derivation B Γ (eqn actualTy ty)))

def TypedFrameFoldNil : Prop :=
  ∀ (scalar : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (dst : OTerm α),
    G B Γ (typedFrameFold scalar) (suc dst) ![z,dst]

def TypedFrameFoldCons : Prop :=
  ∀ (scalar : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ty arg tail headAndTail src dst raw : OTerm α),
    Nonempty (Derivation B Γ (consGraph headAndTail (rawCons ty arg) tail)) →
    Nonempty (Derivation B Γ (addressReport arg dst ty raw)) →
    G B Γ scalar (suc z) ![arg] →
    G B Γ (typedFrameFold scalar) (suc src) ![tail,dst] →
    G B Γ (typedFrameFold scalar) (suc (rawCons ty src)) ![headAndTail,dst]

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedFrameTargetsV2

