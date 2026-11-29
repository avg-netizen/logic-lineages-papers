module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBoundObserverTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralBiAuxRawMemoOpenProof

/-! Physical directed exchange observations on the original typed stack window. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBoundExchangeTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalAcceptance (branch constantZero conjunction)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralBiAuxRawMemoOpenProof (biAuxRawMemo)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundShape)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseRawFunctionFrame (termShape)
open NumberedWindowInternalSparseScalarEdgeTargets (ActualTermExchange)
open NumberedWindowScalarAlgorithm (Settings)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G seedInput)

def notBoundAt (i : Fin 2) : Program 2 :=
  branch (seedInput boundShape i) (constantOne 2) (constantZero 2)

def boundEdgeFront (X : Program 2) : Program 2 :=
  conjunction X (conjunction (notBoundAt 0) (notBoundAt 1))

def BoundEdgeFrontCalibrated : Prop :=
  ∀ (s : Settings) (X : Program 2),
    ActualTermExchange s X → ActualTermExchange s (boundEdgeFront X)

def OpenRawMemoNonAuxiliary : Prop :=
  ∀ (X : Program 2) (V : Program 1) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (q r : OTerm α),
    Nonempty (Derivation B Γ (unary termShape z q)) →
    G B Γ (biAuxRawMemo X V) (suc z) ![q,r] →
    G B Γ X (suc z) ![q,r]

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBoundExchangeTargetsV1
