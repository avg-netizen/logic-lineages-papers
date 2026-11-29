module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralRootDispatchOpenProof
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalOrderSyntaxProof

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonLookupTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z rawCons)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralTypedContextMemoProof (contextualTable selectedContextMemo)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1

def MatrixStageKeys : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (prior old input depth raw : OTerm α),
    let tape : Fin 4 → OTerm α := ![prior,old,input,z]
    D B Γ (eqn (suc prior) (pairTerm depth raw)) →
    D B Γ (programGraph matrixDepth depth tape) ∧ D B Γ (programGraph matrixRaw raw tape)

/-- A physical child lookup at its genuine earlier key is the same
recursive table call with the same passive input. Both graph directions
are available for all outputs, not just a unit success bit. -/
def MatrixEarlierLookup : Prop :=
  ∀ (R depthProgram rawProgram : Program 4) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (prior old input childDepth childRaw value : OTerm α),
    let tape : Fin 4 → OTerm α := ![prior,old,input,z]
    D B Γ (contextualTable R old input prior) →
    D B Γ (ltF (pairTerm childDepth childRaw) (suc prior)) →
    D B Γ (programGraph depthProgram childDepth tape) →
    D B Γ (programGraph rawProgram childRaw tape) →
    (D B Γ (programGraph (matrixChildRow depthProgram rawProgram) value tape) ↔
      D B Γ (programGraph (selectedContextMemo R) value ![input,childDepth,childRaw]))

def MatrixValueFromRow : Prop :=
  ∀ (bound : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (input depth raw value arguments : OTerm α),
    D B Γ (programGraph (selectedContextMemo (singletonMatrixStage bound))
      (rawCons value arguments) ![input,depth,raw]) →
    D B Γ (programGraph (singletonMatrixValue bound) (suc value) ![input,depth,raw])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonLookupTargetsV1
