module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextCellBoundTargetsV1

/-! Fixed sparse witness fields and the actual available number of
original lambda-witness steps. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextPackedFuelTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc)
open NumberedWindowInternalLiteralLambdaFrameProof (lambdaWitnessTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelTargetsV1 (wrappedFuelLoop)

def witnessWraps {α : Type} : Nat → OTerm α → OTerm α
  | 0, w => w
  | n + 1, w => lambdaWitnessTerm (witnessWraps n w)

def successorCount {α : Type} : Nat → OTerm α → OTerm α
  | 0, n => n
  | k + 1, n => suc (successorCount k n)

def OpenWrappedFuelFloor : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (n cap bound : OTerm α),
    D B Γ (programGraph wrappedFuelLoop bound ![n,cap]) → D B Γ (ltF cap (suc bound))

def OpenWrappedPackedFuel : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (fields : List (OTerm α)) (tag count cap prior : OTerm α),
    let steps := fields.length + 1
    let upper := witnessWraps steps prior
    D B Γ (programGraph wrappedFuelLoop prior ![count,cap]) →
    D B Γ (ltF tag (suc prior)) →
    (∀ t ∈ fields, D B Γ (ltF t (suc prior))) →
    D B Γ (programGraph wrappedFuelLoop upper ![successorCount steps count,cap] ⊓
      ltF (rawCons tag (packedBody fields)) (suc upper))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextPackedFuelTargetsV1
