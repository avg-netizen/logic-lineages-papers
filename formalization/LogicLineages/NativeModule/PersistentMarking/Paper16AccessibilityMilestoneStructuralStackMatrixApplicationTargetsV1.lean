module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonLookupTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonRankTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameTargets

/-! The shared structural matrix rebuilds an application from two actual smaller rows. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixApplicationTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralTypedContextMemoProof (selectedContextMemo)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc rawCons)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1
  (singletonMatrixStage singletonMatrixValue)

def MatrixApplicationIntro : Prop :=
  ∀ (bound : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (input depth dom cod fn arg fx ax fl al : OTerm α),
    let R := singletonMatrixStage bound
    D B Γ (programGraph (selectedContextMemo R) (rawCons fx fl) ![input,depth,fn]) →
    D B Γ (programGraph (selectedContextMemo R) (rawCons ax al) ![input,depth,arg]) →
    D B Γ (programGraph (singletonMatrixValue bound) (suc (auxiliaryTerm dom cod fx ax))
      ![input,depth,auxiliaryTerm dom cod fn arg])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixApplicationTargetsV1
