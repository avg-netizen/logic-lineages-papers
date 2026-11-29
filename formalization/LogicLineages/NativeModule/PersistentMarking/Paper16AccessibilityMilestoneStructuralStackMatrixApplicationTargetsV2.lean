module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixApplicationTargetsV1

/-! The open parent call retains its actual transformed function and argument. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixApplicationTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralTypedContextMemoProof (selectedContextMemo)
open NumberedWindowInternalSparseFieldCell (cellHead)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc unary)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1
  (singletonMatrixStage singletonMatrixValue)

def MatrixApplicationRowIntro : Prop :=
  ∀ (bound : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (input depth dom cod fn arg fx ax fr ar : OTerm α),
    let R := singletonMatrixStage bound
    D B Γ (programGraph (selectedContextMemo R) fr ![input,depth,fn]) →
    D B Γ (unary cellHead fx fr) →
    D B Γ (programGraph (selectedContextMemo R) ar ![input,depth,arg]) →
    D B Γ (unary cellHead ax ar) →
    D B Γ (programGraph (singletonMatrixValue bound) (suc (auxiliaryTerm dom cod fx ax))
      ![input,depth,auxiliaryTerm dom cod fn arg])

def MatrixApplicationCases : Prop :=
  ∀ (bound : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (input depth dom cod fn arg out : OTerm α) (goal : Formula α),
    let M := singletonMatrixValue bound
    D B Γ (programGraph M (suc out) ![input,depth,auxiliaryTerm dom cod fn arg]) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (f a : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      D B Δ (programGraph M (suc f) ![input.relabel j,depth.relabel j,fn.relabel j]) →
      D B Δ (programGraph M (suc a) ![input.relabel j,depth.relabel j,arg.relabel j]) →
      D B Δ (eqn (out.relabel j) (auxiliaryTerm (dom.relabel j) (cod.relabel j) f a)) →
      D B Δ (goal.relabel j)) →
    D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixApplicationTargetsV2
