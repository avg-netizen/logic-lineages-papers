module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonRunsTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonInterchangeRunsTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundInstance)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)

structure SingletonInterchangeRuns (H : Program 2) (B : Positive (Fin 1))
    {α : Type} (Γ : List (Formula α))
    (outside inside mapped lower higher depth raw insideFirst left outsideFirst right : OTerm α) : Prop where
  inner : D B Γ (matrixColumnReport true (boundInstance H) inside depth raw insideFirst)
  outsideAfter : D B Γ (matrixColumnReport true (boundInstance H) outside lower insideFirst left)
  outsideBefore : D B Γ (matrixColumnReport true (boundInstance H) outside higher raw outsideFirst)
  mappedAfter : D B Γ (matrixColumnReport true (boundInstance H) mapped depth outsideFirst right)

/-- The three regions in which neither substitution hits a bound index.
The actual two outputs agree because the original selected callbacks
both retain or decrement the same physical index. -/
def OpenSingletonInterchangeNonhits : Prop :=
  ∀ (H : Program 2) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (outside inside mapped lower higher depth ty index first left second right : OTerm α),
    let raw := NumberedWindowInternalCoverNamedLeavesTargets.namedTerm 1 ty index
    SingletonInterchangeRuns H B Γ outside inside mapped lower higher depth raw first left second right →
    (D B Γ (ltF index depth) → D B Γ (ltF index lower) → D B Γ (ltF index higher) →
      D B Γ (eqn left right)) ∧
    (∀ pred,
      D B Γ (ltF depth index) → D B Γ (eqn index (suc pred)) →
      D B Γ (ltF pred lower) → D B Γ (ltF index higher) →
      D B Γ (eqn left right)) ∧
    (∀ pred pp,
      D B Γ (ltF depth index) → D B Γ (ltF higher index) →
      D B Γ (eqn index (suc pred)) → D B Γ (eqn pred (suc pp)) →
      D B Γ (ltF lower pred) → D B Γ (ltF depth pred) →
      D B Γ (eqn left right))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonInterchangeRunsTargetsV1
