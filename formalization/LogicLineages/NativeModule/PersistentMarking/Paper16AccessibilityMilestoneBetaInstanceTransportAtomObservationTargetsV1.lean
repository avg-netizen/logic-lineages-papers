module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportCongruenceTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportAtomicTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLeastOnFixedPointProof

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportAtomObservationTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelope (field)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z unary)
open NumberedWindowInternalLiteralAtomicRawShapeProof (freeTerm bottomTerm)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (boundTerm)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open NumberedWindowInternalLiteralNormalizedAuxSyntaxProof (unitAuxSyntax)
open NumberedWindowInternalLiteralLeastOnFixedPointProof (WindowEndpoints)
open NumberedWindowInternalLiteralRoundObserverTargets (Preserves)
open NumberedWindowInternalSparseRoundObservationTargets (closed observed)
open Paper16AccessibilityMilestoneBetaInstanceTransportAtomicTargetsV1 (selectedSingleton)
open Paper16AccessibilityMilestoneBetaInstanceTransportCongruenceTargetsV1 (argumentObserver)

/-- A literal free or bottom body whose singleton result keeps this exact code. -/
def retainedAtom {α : Type} (bottom : Bool) (ty n : OTerm α) : OTerm α :=
  if bottom then bottomTerm ty else freeTerm ty n

/-- At an actual positive singleton run, an argument observation reads the
result from its original least call. The equation holds at any output. -/
def KnownBetaArgumentObservation : Prop :=
  ∀ (U : Program 2) (L : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (fn ctx dom cod arg body r value : OTerm α),
    D B Γ (unary (field 1) body fn) →
    D B Γ (programGraph U (suc r) ![arg,body]) →
    (D B Γ (observed (argumentObserver U L) ctx dom cod fn arg value) ↔
      D B Γ (programGraph L value ![ctx,cod,r]))

/-- The actual one-exchange law of the installed singleton for a held
lambda whose body is a literal free variable or typed bottom. Each
argument's validity is discharged from its original endpoint window. -/
def RetainedAtomArgumentClosed : Prop :=
  ∀ (s : Settings) (base : Program 2) (T V TV baseM : Program 1) (E : Program 4)
    (H : Program 2) (seed L : Program 3),
    WindowEndpoints (joinedAuxiliaryWindow s base T V TV baseM) E →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
      (ctx dom cod fn n value : OTerm α) (bottom : Bool),
    let Valid := unitAuxSyntax V TV
    let U := selectedSingleton Valid H seed
    let body := retainedAtom bottom cod n
    D B Γ (unary (field 1) body fn) →
    D B Γ (unary Valid (suc z) body) →
    D B Γ (closed E (argumentObserver U L) ctx dom dom cod fn value)

/-- With a discharged ground variable body, the actual singleton returns
its current argument. The known result least observer therefore pays the
one-exchange law in the same ground fiber. -/
def BoundZeroArgumentClosed : Prop :=
  ∀ (s : Settings) (base : Program 2) (T V TV baseM : Program 1) (E : Program 4)
    (H : Program 2) (seed L : Program 3),
    WindowEndpoints (joinedAuxiliaryWindow s base T V TV baseM) E → Preserves E L →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
      (ctx ty fn value : OTerm α),
    let Valid := unitAuxSyntax V TV
    let U := selectedSingleton Valid H seed
    let body := boundTerm ty z
    D B Γ (unary (field 1) body fn) →
    D B Γ (unary Valid (suc z) body) →
    D B Γ (closed E (argumentObserver U L) ctx ty ty ty fn value)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportAtomObservationTargetsV1

