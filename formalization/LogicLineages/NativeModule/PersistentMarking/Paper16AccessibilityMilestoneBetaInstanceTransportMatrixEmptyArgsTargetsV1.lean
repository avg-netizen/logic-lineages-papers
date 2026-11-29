module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonArgsTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonTableCasesTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEmptyArgsTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalSparseFieldCell (cellTail)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralTypedContextMemoProof (contextualTable selectedContextMemo)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1

def matrixArgumentValue (bound : Program 3) : Program 3 :=
  .composition cellTail (fun _ : Fin 1 => selectedContextMemo (singletonMatrixStage bound))

/-- Arguments are observed directly from their original row. In
particular the empty argument list at the initial zero key is a real
zero result, although the entire scratch row there is zero rather than
a physical pair cell. -/
def MatrixEmptyArgumentValue : Prop :=
  ∀ (bound : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (arg depth : OTerm α),
    D B Γ (programGraph (matrixArgumentValue bound) z ![arg,depth,z])

/-- An earlier argument observation can be read at the current tape
even if the earlier complete row is the zero seed. -/
def MatrixEarlierArgumentValue : Prop :=
  ∀ (bound : Program 3) (depthProgram rawProgram : Program 4)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (prior old input depth raw out : OTerm α),
    let R := singletonMatrixStage bound
    let tape : Fin 4 → OTerm α := ![prior,old,input,z]
    D B Γ (contextualTable R old input prior) →
    D B Γ (ltF (pairTerm depth raw) (suc prior)) →
    D B Γ (programGraph depthProgram depth tape) →
    D B Γ (programGraph rawProgram raw tape) →
    D B Γ (programGraph (matrixArgumentValue bound) out ![input,depth,raw]) →
    D B Γ (programGraph (matrixChildArgs depthProgram rawProgram) out tape)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEmptyArgsTargetsV1
