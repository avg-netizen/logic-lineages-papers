module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonInterchangeRunsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonRunsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixStageBoundProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonInterchangeRunsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm trans cancelSuc)
open ID1Completion.InternalControlGraphSupportProof (valueUnique)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundInstance)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1 (singletonMatrixValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixStageBoundProofV1 (exact_MatrixValueAtBound)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonRunsProofV1 (exact_OpenLexicalSingletonRuns)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonInterchangeRunsTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem keepIndex (H : Program 2) (arg depth ty index : OTerm α)
    (prior : D B Γ (ltF index depth)) :
    D B Γ (matrixColumnReport true (boundInstance H) arg depth (namedTerm 1 ty index) (namedTerm 1 ty index)) :=
  exact_MatrixValueAtBound (boundInstance H) B α Γ arg depth ty index (namedTerm 1 ty index)
    ((exact_OpenLexicalSingletonRuns H B α Γ arg depth ty index).1 prior)

private theorem decrement (H : Program 2) (arg depth ty index previous : OTerm α)
    (passed : D B Γ (ltF depth index)) (same : D B Γ (eqn index (suc previous))) :
    D B Γ (matrixColumnReport true (boundInstance H) arg depth (namedTerm 1 ty index) (namedTerm 1 ty previous)) :=
  exact_MatrixValueAtBound (boundInstance H) B α Γ arg depth ty index (namedTerm 1 ty previous)
    ((exact_OpenLexicalSingletonRuns H B α Γ arg depth ty index).2.1 previous passed same)

theorem exact_SingletonObservedEq (H : Program 2) (arg depth raw a b : OTerm α)
    (first : D B Γ (matrixColumnReport true (boundInstance H) arg depth raw a))
    (second : D B Γ (matrixColumnReport true (boundInstance H) arg depth raw b)) : D B Γ (eqn a b) :=
  (valueUnique (singletonMatrixValue (boundInstance H)) (suc a) (suc b) ![arg,depth,raw] first second).map cancelSuc

theorem exact_SingletonObservedRetape (H : Program 2) (arg depth raw target out : OTerm α)
    (eq : D B Γ (eqn raw target)) (graph : D B Γ (matrixColumnReport true (boundInstance H) arg depth raw out)) :
    D B Γ (matrixColumnReport true (boundInstance H) arg depth target out) :=
  inputsTransport (singletonMatrixValue (boundInstance H)) (suc out) ![arg,depth,raw] ![arg,depth,target]
    (fun i => Fin.cases ⟨refl arg⟩ (Fin.cases ⟨refl depth⟩ (Fin.cases eq (fun j => Fin.elim0 j))) i) graph

theorem exact_SingletonObservedTwoPass (H : Program 2) (a b d e raw actual observed expected result : OTerm α)
    (first : D B Γ (matrixColumnReport true (boundInstance H) a d raw actual))
    (second : D B Γ (matrixColumnReport true (boundInstance H) b e actual observed))
    (firstExpected : D B Γ (matrixColumnReport true (boundInstance H) a d raw expected))
    (secondExpected : D B Γ (matrixColumnReport true (boundInstance H) b e expected result)) :
    D B Γ (eqn observed result) :=
  exact_SingletonObservedEq H b e expected observed result
    (exact_SingletonObservedRetape H b e actual expected observed
      (exact_SingletonObservedEq H a d raw actual expected first firstExpected) second) secondExpected

theorem exact_OpenSingletonInterchangeNonhits : OpenSingletonInterchangeNonhits := by
  intro H B α Γ outside inside mapped lower higher depth ty index first left second right raw runs
  have compare (lx rx expected : OTerm α)
      (i : D B Γ (matrixColumnReport true (boundInstance H) inside depth raw lx))
      (j : D B Γ (matrixColumnReport true (boundInstance H) outside lower lx expected))
      (k : D B Γ (matrixColumnReport true (boundInstance H) outside higher raw rx))
      (m : D B Γ (matrixColumnReport true (boundInstance H) mapped depth rx expected)) :
      D B Γ (eqn left right) := by
    obtain ⟨leftEq⟩ := exact_SingletonObservedTwoPass H inside outside depth lower raw first left lx expected
      runs.inner runs.outsideAfter i j
    obtain ⟨rightEq⟩ := exact_SingletonObservedTwoPass H outside mapped higher depth raw second right rx expected
      runs.outsideBefore runs.mappedAfter k m
    exact ⟨trans leftEq (symm rightEq)⟩
  refine ⟨?_,?_,?_⟩
  · intro firstDepth leftDepth rightDepth
    exact compare raw raw raw (keepIndex H inside depth ty index firstDepth)
      (keepIndex H outside lower ty index leftDepth) (keepIndex H outside higher ty index rightDepth)
      (keepIndex H mapped depth ty index firstDepth)
  · intro pred after same leftDepth rightDepth
    let lowered := namedTerm 1 ty pred
    exact compare lowered raw lowered (decrement H inside depth ty index pred after same)
      (keepIndex H outside lower ty pred leftDepth) (keepIndex H outside higher ty index rightDepth)
      (decrement H mapped depth ty index pred after same)
  · intro pred pp after outsidePast same older leftPast rightPast
    let lowered := namedTerm 1 ty pred
    let twice := namedTerm 1 ty pp
    exact compare lowered lowered twice (decrement H inside depth ty index pred after same)
      (decrement H outside lower ty pred pp leftPast older)
      (decrement H outside higher ty index pred outsidePast same)
      (decrement H mapped depth ty pred pp rightPast older)

#print axioms exact_SingletonObservedEq
#print axioms exact_SingletonObservedRetape
#print axioms exact_SingletonObservedTwoPass
#print axioms exact_OpenSingletonInterchangeNonhits

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonInterchangeRunsProofV1
