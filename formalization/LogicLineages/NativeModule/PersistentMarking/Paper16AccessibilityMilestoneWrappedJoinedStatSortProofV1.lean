module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatSortTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatSortFoldProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralCountConverseProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsBindingProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.SourceComputabilityCompletion.SixSol20261113.Erasure.SortWeightedSortProof

/-! Frozen 49538cd6. All needles agree by the original weighted sort
preservation instantiated at the equality indicator. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatSortProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalApplicationCertificateConstructors (graph1)
open ID1Completion.InternalClosedProgramsBindingProof (actualFiniteUniversalIntroduction)
open ID1Completion.InternalControlGraphSupportProof (valueUnique)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open ID1Completion.SourceComputabilityCompletion.OriginalNumericListSort (sort)
open ID1Completion.SourceComputabilityCompletion.SixSol20261113.Erasure.SortWeightedDefinitions (weighted)
open ID1Completion.SourceComputabilityCompletion.SixSol20261113.Erasure.SortWeightedSortProof (actualSort)
open NumberedWindowInternalLiteralCount (entryCount)
open NumberedWindowInternalLiteralCountAllQueriesTargets (agreement agreementBody)
open NumberedWindowInternalLiteralCountConverseProof (exact_LiteralAgreementAccept)
open NumberedWindowInternalLiteralCountSupportedTargets (counted)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (hyp wk impI andL andR)
open Paper16AccessibilityMilestoneWrappedJoinedStatSortFoldProofV1 (exact_OpenStatEntryWeight)
open Paper16AccessibilityMilestoneWrappedJoinedStatSortTargetsV1

attribute [local irreducible] programGraph

private theorem finTwo {α : Type} (a b : OTerm α) :
    (Fin.cons a (Fin.cons b Fin.elim0) : Fin 2 → OTerm α) = ![a,b] := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)) i

private theorem finOne {α : Type} (a : OTerm α) :
    (Fin.cons a Fin.elim0 : Fin 1 → OTerm α) = ![a] := by
  funext i
  exact Fin.cases rfl (fun j => Fin.elim0 j) i

theorem exact_OpenStatSortedPermutation : OpenStatSortedPermutation := by
  intro B α Γ raw sorted sortedRun
  apply exact_LiteralAgreementAccept B α Γ sorted raw
  unfold agreement
  apply actualFiniteUniversalIntroduction B α 3 Γ (agreementBody sorted raw)
  let β := α ⊕ Fin 3
  let j : α → β := Sum.inl
  let n := raw.relabel j
  let s := sorted.relabel j
  let key : OTerm β := .var (.inr 0)
  let x : OTerm β := .var (.inr 1)
  let y : OTerm β := .var (.inr 2)
  let query := counted s key x ⊓ counted n key y
  let Δ := Γ.map (fun f => f.relabel j)
  let Θ := query :: Δ
  have keep : ∀ f ∈ Γ, f.relabel j ∈ Θ := fun f mem =>
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f,mem,rfl⟩)
  change D B Δ (query.imp (eqn x y))
  apply impI
  have own : D B Θ query := hyp
  have xWeight := exact_OpenStatEntryWeight B β Θ s key x (andL own)
  have yWeight := exact_OpenStatEntryWeight B β Θ n key y (andR own)
  have movedSort := renameInto sortedRun j Θ keep
  rw [unaryRename] at movedSort
  change D B Θ (programGraph sort s ![n]) at movedSort
  have ran : D B Θ (graph1 sort s n) := by
    simpa only [graph1,finOne] using movedSort
  have moved : D B Θ (programGraph (weighted statEntryWeight) y ![s,key]) := by
    simpa only [finTwo] using actualSort 1 statEntryWeight B β Θ n s y (Fin.cons key Fin.elim0) ran
      (by simpa only [finTwo] using yWeight)
  exact valueUnique (weighted statEntryWeight) x y ![s,key] xWeight moved

#print axioms exact_OpenStatSortedPermutation

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatSortProofV1
