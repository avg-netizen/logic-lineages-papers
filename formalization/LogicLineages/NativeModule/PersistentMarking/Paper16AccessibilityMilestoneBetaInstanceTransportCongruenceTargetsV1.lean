module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportObserverTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchProgramDefinitions
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeTargets
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceDefinitions

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportCongruenceTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators
open ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptance (branch constantZero)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalSparsePathEnvelope (field)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc rawCons unary)
open NumberedWindowInternalFreshProbeDispatchProgram (predOne)
open NumberedWindowInternalLiteralPackedLeastOnProof (leastOnGraph)
open NumberedWindowInternalSparseRoundObservationTargets (closed observed)

/-- The open tape is function, context, domain, codomain, argument.
The original lambda-body field is used by the singleton computation. -/
def singletonOutput (U : Program 2) : Program 5 :=
  .composition U ![.projection 4,.composition (field 1) ![.projection 0] ]

/-- A successful output is the actual least address coordinate of the
singleton instance. A failed singleton never calls the least program
at a default raw term. -/
def functionObserver (U : Program 2) (L : Program 3) : Program 5 :=
  let run := singletonOutput U
  let raw := Program.composition predOne ![run]
  let choose := Program.composition L ![.projection 1,.projection 3,raw]
  branch run (constantZero 5) choose

/-- In the argument observer the exchanged argument occupies slot zero
and the held function occupies slot four. -/
def argumentObserver (U : Program 2) (L : Program 3) : Program 5 :=
  .composition (functionObserver U L) ![.projection 4,.projection 1,.projection 2,.projection 3,.projection 0]

def BetaObservationIntro : Prop :=
  ∀ (U : Program 2) (L : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (f ctx dom cod a body r k : OTerm α),
    Nonempty (Derivation B Γ (unary (field 1) body f)) →
    Nonempty (Derivation B Γ (programGraph U (suc r) ![a,body])) →
    Nonempty (Derivation B Γ (programGraph L (suc k) ![ctx,cod,r])) →
    Nonempty (Derivation B Γ (observed (functionObserver U L) ctx dom cod a f (suc k)))

def BetaObservationSwap : Prop :=
  ∀ (U : Program 2) (L : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (f ctx dom cod a value : OTerm α),
    Nonempty (Derivation B Γ (observed (functionObserver U L) ctx dom cod a f value)) ↔
    Nonempty (Derivation B Γ (observed (argumentObserver U L) ctx dom cod f a value))

/-- Two actual least calls transfer a beta observation to the canonical
function and argument, once each original single-exchange law holds in
the same open context. Only the designated operand varies at each step. -/
def CanonicalBetaObservation : Prop :=
  ∀ (C : Program 3) (E : Program 4) (s : Settings) (U : Program 2) (L : Program 3)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx dom cod f fn a arg value : OTerm α),
    Nonempty (Derivation B Γ (observed (functionObserver U L) ctx dom cod a f value)) →
    Nonempty (Derivation B Γ (closed E (functionObserver U L) ctx (rawCons dom cod) dom cod a value)) →
    Nonempty (Derivation B Γ (leastOnGraph C E s ctx (rawCons dom cod) f fn)) →
    Nonempty (Derivation B Γ (closed E (argumentObserver U L) ctx dom dom cod fn value)) →
    Nonempty (Derivation B Γ (leastOnGraph C E s ctx dom a arg)) →
    Nonempty (Derivation B Γ (observed (functionObserver U L) ctx dom cod arg fn value))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportCongruenceTargetsV1
