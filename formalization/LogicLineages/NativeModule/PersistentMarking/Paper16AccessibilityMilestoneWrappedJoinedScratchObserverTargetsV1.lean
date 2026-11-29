module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeInstHeadTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypedMemoLeastLawsProof

/-! A scratch observer on the original typed tape, with the exact licensed
constructor headers and a successor stamp for its actual scratch report. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedScratchObserverTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch constantZero)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open LogicLineages.ComputabilityKnowledge.GorbowVerifierNormalization (normalize)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalAtomicApplicationShape (addressEmitter)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralRoundObserverTargets (Preserves observe)
open NumberedWindowInternalLiteralTypedMemoLeastLawsProof (memoFilteredLeast)
open NumberedWindowInternalLiteralTypedMemoUnfoldingProof (recursiveTypedMemo)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (scratchBag)
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (guardedChildLeast)
open Paper16AccessibilityMilestoneSharedExchangeInstHeadTargetsV1 (SelectedConstructorScratchStable)

def constructorRawShape : Program 1 :=
  branch (normalize (header 5 5)) (normalize (header 4 2)) (constantOne 1)

def constructorOnTape : Program 3 :=
  .composition constructorRawShape (fun _ : Fin 1 => .projection 2)

def scratchAtTape (i : Program 1) (G : Program 3) (types : List Nat) (extras : Bool) : Program 3 :=
  .composition (scratchBag i G types extras) (fun _ : Fin 1 => addressEmitter)

def constructorScratchObserver (i : Program 1) (G : Program 3) (types : List Nat) (extras : Bool) :
    Program 3 :=
  branch constructorOnTape (constantZero 3)
    (.composition .succ (fun _ : Fin 1 => scratchAtTape i G types extras))

def ConstructorScratchObserverIntro : Prop :=
  ∀ (i : Program 1) (G : Program 3) (types : List Nat) (extras : Bool)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx ty raw bag : OTerm α),
    (D B Γ (unary (header 4 2) (suc z) raw) ∨ D B Γ (unary (header 5 5) (suc z) raw)) →
    D B Γ (unary (scratchBag i G types extras) bag (addressTerm ctx ty raw)) →
    D B Γ (observe (constructorScratchObserver i G types extras) ctx ty raw (suc bag))

def ConstructorScratchObserverRead : Prop :=
  ∀ (i : Program 1) (G : Program 3) (types : List Nat) (extras : Bool)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx ty raw bag : OTerm α),
    D B Γ (observe (constructorScratchObserver i G types extras) ctx ty raw (suc bag)) →
    D B Γ (unary (scratchBag i G types extras) bag (addressTerm ctx ty raw))

def SelectedScratchStableOfObserver : Prop :=
  ∀ (i : Program 1) (Q C : Program 3) (Base : Program 4) (s : Settings) (types : List Nat),
    let E := recursiveTypedMemo Base
    let L := memoFilteredLeast C Base s
    (∀ extras : Bool, Preserves E (constructorScratchObserver i (guardedChildLeast Q L) types extras)) →
    SelectedConstructorScratchStable i Q L types

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedScratchObserverTargetsV1
