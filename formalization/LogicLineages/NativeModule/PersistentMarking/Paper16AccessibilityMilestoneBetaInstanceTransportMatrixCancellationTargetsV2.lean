module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEmptyArgsTargetsV1
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsDefinitions
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsDefinitions
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalStrongInductionDefinitions

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalApplicationCertificateConstructors (graph3)
open ID1Completion.InternalClosedPrograms (allBlock)
open ID1Completion.InternalStrongInduction (below)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundInstance)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEmptyArgsTargetsV1

def cancellationTerm {α : Type} (H : Program 2)
    (raw arg amount cutoff raised expected : OTerm α) : Formula α :=
  (graph3 matrixShiftValue (suc raised) (suc amount) cutoff raw ⊓
    graph3 matrixShiftValue (suc expected) amount cutoff raw).imp
    (graph3 (singletonMatrixValue (boundInstance H)) (suc expected) arg
      (OrdinaryArithmetic.addTerm amount cutoff) raised)

def cancellationArgs {α : Type} (H : Program 2)
    (raw arg amount cutoff raised expected : OTerm α) : Formula α :=
  (graph3 (matrixArgumentValue matrixShiftBound) raised (suc amount) cutoff raw ⊓
    graph3 (matrixArgumentValue matrixShiftBound) expected amount cutoff raw).imp
    (graph3 (matrixArgumentValue (boundInstance H)) expected arg
      (OrdinaryArithmetic.addTerm amount cutoff) raised)

def cancellationMatrix {α : Type} (H : Program 2) (raw : OTerm α) : Formula (α ⊕ Fin 5) :=
  let arg : OTerm (α ⊕ Fin 5) := .var (.inr 0)
  let amount : OTerm (α ⊕ Fin 5) := .var (.inr 1)
  let cutoff : OTerm (α ⊕ Fin 5) := .var (.inr 2)
  let raised : OTerm (α ⊕ Fin 5) := .var (.inr 3)
  let expected : OTerm (α ⊕ Fin 5) := .var (.inr 4)
  let raw' := raw.relabel Sum.inl
  cancellationTerm H raw' arg amount cutoff raised expected ⊓
    cancellationArgs H raw' arg amount cutoff raised expected

/-- Both physical columns use the same closed induction predicate; the
argument, shift amount, cutoff, and both images are bound internally. -/
def cancellationAtRaw {α : Type} (H : Program 2) (raw : OTerm α) : Formula α :=
  allBlock (cancellationMatrix H raw)

def cancellationPredicate {α : Type} (H : Program 2) : Formula (α ⊕ Fin 1) :=
  cancellationAtRaw H (.var (.inr 0))

def cancellationBelowRaw {α : Type} (H : Program 2) (raw : OTerm α) : Formula α :=
  below (cancellationPredicate H) raw

def MatrixCancellationStep : Prop :=
  ∀ (H : Program 2) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (raw : OTerm α),
    D B Γ (cancellationBelowRaw H raw) → D B Γ (cancellationAtRaw H raw)

def MatrixCancellation : Prop :=
  ∀ (H : Program 2) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (raw : OTerm α),
    D B Γ (cancellationAtRaw H raw)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationTargetsV2
