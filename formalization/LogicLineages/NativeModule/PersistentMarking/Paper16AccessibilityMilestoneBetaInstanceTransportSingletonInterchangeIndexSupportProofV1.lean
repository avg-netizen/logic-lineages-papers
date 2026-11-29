module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonInterchangeRunsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonInterchangeRunsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixTermRowProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNamedLeavesOpenDataProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalUnpairArithmeticProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalPairingOrderArithmeticProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAdditionLawsProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonInterchangeIndexSupportProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn sucRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl trans congSuc)
open ID1Completion.InternalAdditionLawsProof (leftZero leftSuccessor)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF addRelabel)
open ID1Completion.InternalSquareRootArithmeticSupportProof (orderLeft orderRight)
open ID1Completion.InternalUnpairArithmeticProof (addStrictLeft)
open ID1Completion.InternalOriginalPairingOrderArithmeticProof (withHyp)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalCoverNamedLeavesOpenDataProof (namedRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1 (matrixColumnReportRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixTermRowProofV1 (exact_MatrixRawConsCongruence)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonInterchangeRunsTargetsV1 (SingletonInterchangeRuns)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonInterchangeRunsProofV1 (exact_SingletonObservedRetape)

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

theorem exact_InterchangeSuccessorStrict (a b : OTerm α) (prior : D B Γ (ltF a b)) :
    D B Γ (ltF (suc a) (suc b)) := by
  obtain ⟨grown⟩ := addStrictLeft (suc z) a b prior
  have left : Derivation B Γ (eqn (OrdinaryArithmetic.addTerm (suc z) a) (suc a)) :=
    trans (leftSuccessor z a) (congSuc (leftZero a))
  have right : Derivation B Γ (eqn (OrdinaryArithmetic.addTerm (suc z) b) (suc b)) :=
    trans (leftSuccessor z b) (congSuc (leftZero b))
  exact ⟨orderRight (suc a) right (orderLeft (OrdinaryArithmetic.addTerm (suc z) b) left grown)⟩

def exact_InterchangeNamedCongruence (ty : OTerm α) {i j : OTerm α} (same : Derivation B Γ (eqn i j)) :
    Derivation B Γ (eqn (namedTerm 1 ty i) (namedTerm 1 ty j)) :=
  exact_MatrixRawConsCongruence (refl _) (exact_MatrixRawConsCongruence (refl ty)
    (exact_MatrixRawConsCongruence same (refl z)))

theorem exact_InterchangeRunsWeaken (H : Program 2)
    (outside inside mapped lower higher depth raw first left second right : OTerm α)
    (actual : SingletonInterchangeRuns H B Γ outside inside mapped lower higher depth raw first left second right)
    (p : Formula α) :
    SingletonInterchangeRuns H B (p :: Γ) outside inside mapped lower higher depth raw first left second right :=
  ⟨withHyp actual.inner p,withHyp actual.outsideAfter p,withHyp actual.outsideBefore p,withHyp actual.mappedAfter p⟩

theorem exact_InterchangeRunsRetape (H : Program 2)
    (outside inside mapped lower higher depth raw moved first left second right : OTerm α)
    (actual : SingletonInterchangeRuns H B Γ outside inside mapped lower higher depth raw first left second right)
    (same : D B Γ (eqn raw moved)) :
    SingletonInterchangeRuns H B Γ outside inside mapped lower higher depth moved first left second right :=
  ⟨exact_SingletonObservedRetape H inside depth raw moved first same actual.inner,actual.outsideAfter,
    exact_SingletonObservedRetape H outside higher raw moved second same actual.outsideBefore,actual.mappedAfter⟩

theorem exact_InterchangeRunsRename {β : Type} (H : Program 2)
    (outside inside mapped offset depth ty index first left second right : OTerm α)
    (actual : SingletonInterchangeRuns H B Γ outside inside mapped (OrdinaryArithmetic.addTerm offset depth)
      (suc (OrdinaryArithmetic.addTerm offset depth)) depth (namedTerm 1 ty index) first left second right)
    (j : α → β) (Δ : List (Formula β)) (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ) :
    SingletonInterchangeRuns H B Δ (outside.relabel j) (inside.relabel j) (mapped.relabel j)
      (OrdinaryArithmetic.addTerm (offset.relabel j) (depth.relabel j))
      (suc (OrdinaryArithmetic.addTerm (offset.relabel j) (depth.relabel j))) (depth.relabel j)
      (namedTerm 1 (ty.relabel j) (index.relabel j))
      (first.relabel j) (left.relabel j) (second.relabel j) (right.relabel j) := by
  constructor
  · simpa only [matrixColumnReportRename,namedRename,addRelabel,sucRelabel] using renameInto actual.inner j Δ keep
  · simpa only [matrixColumnReportRename,namedRename,addRelabel,sucRelabel] using renameInto actual.outsideAfter j Δ keep
  · simpa only [matrixColumnReportRename,namedRename,addRelabel,sucRelabel] using renameInto actual.outsideBefore j Δ keep
  · simpa only [matrixColumnReportRename,namedRename,addRelabel,sucRelabel] using renameInto actual.mappedAfter j Δ keep

#print axioms exact_InterchangeSuccessorStrict
#print axioms exact_InterchangeNamedCongruence
#print axioms exact_InterchangeRunsWeaken
#print axioms exact_InterchangeRunsRetape
#print axioms exact_InterchangeRunsRename

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonInterchangeIndexSupportProofV1
