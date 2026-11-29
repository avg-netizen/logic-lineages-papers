module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackImageLeastTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackObservationEdgeProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicLeastOpenProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralHeaderLeastOpenProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralFullAuxiliaryDecoratorProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypedDualMemoProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypedMemoStageProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralEnrichedEdgeReversalProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof

/-! Full physical least observation on each actual mapped edge.
Frozen target SHA-256 `3a779078426c7620ed7d0a8e5718f9adf664823110a1feda602808b25e30018a`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackImageLeastProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalControlGraphSupportProof (programRename valueUnique outputTransport)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl sucNeZeroApply)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalFreshProbeProof (optionGraphCases)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalLiteralAtomicLeastOpenProof (exact_OpenAtomicLeastReport)
open NumberedWindowInternalLiteralHeaderLeastOpenProof (exact_OpenLiteralHeaderLeastReport)
open NumberedWindowInternalLiteralHeaderLeastGuardProof (headerLeast)
open NumberedWindowInternalLiteralFullAuxiliaryDecoratorProof
  (fullAuxiliaryDecorator exact_FullAuxiliaryDecoratorOpen)
open NumberedWindowInternalLiteralTypedDualMemoProof (exact_OpenDualContextMemoReverse)
open NumberedWindowInternalLiteralTypedMemoStageProof (typedMemoStage)
open NumberedWindowInternalLiteralEnrichedEdgeReversalProof (CanReverse edgeRename)
open NumberedWindowInternalLiteralRoundObserverTargets (Preserves)
open NumberedWindowInternalLiteralTypedMemoUnfoldingProof (recursiveTypedMemo)
open NumberedWindowInternalLiteralTypedMemoLeastLawsProof (MemoSelectedReports memoFilteredLeast)
open NumberedWindowInternalLiteralPackedLeastOnProof (packedLeastOn)
open NumberedWindowInternalSparseDirectedSeen (acceptEdge)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackObservationEdgeProofV2 (exact_FrameImageObservationRead)
open Paper16AccessibilityMilestoneStructuralStackImageLeastTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem positive (C : Program 3) (Base : Program 4) (s : Settings)
    (stable : Preserves (recursiveTypedMemo Base) (packedLeastOn C (recursiveTypedMemo Base) s))
    (selected : MemoSelectedReports C s Base) (ctx ty q r k : OTerm α)
    (edge : Nonempty (Derivation B Γ (acceptEdge (recursiveTypedMemo Base) ctx ty q r)))
    (held : G B Γ (memoFilteredLeast C Base s) (suc k) ![ctx,ty,q]) :
    G B Γ (memoFilteredLeast C Base s) (suc k) ![ctx,ty,r] := by
  let raw := packedLeastOn C (recursiveTypedMemo Base) s
  let mid := fullAuxiliaryDecorator raw
  obtain ⟨atomic⟩ := exact_OpenAtomicLeastReport (headerLeast mid) ctx ty q k held
  obtain ⟨header⟩ := exact_OpenLiteralHeaderLeastReport mid ctx ty q k ⟨.conjunctionLeft atomic⟩
  have original := exact_FullAuxiliaryDecoratorOpen.erase raw B α Γ ctx ty q k ⟨.conjunctionLeft header⟩
  exact selected B α Γ ctx ty r k (stable B α Γ ctx ty q r (suc k) edge original)

private theorem remainsZero (C : Program 3) (Base : Program 4) (s : Settings)
    (stable : Preserves (recursiveTypedMemo Base) (packedLeastOn C (recursiveTypedMemo Base) s))
    (selected : MemoSelectedReports C s Base) (ctx ty q r : OTerm α)
    (back : Nonempty (Derivation B Γ (acceptEdge (recursiveTypedMemo Base) ctx ty r q)))
    (held : G B Γ (memoFilteredLeast C Base s) z ![ctx,ty,q]) :
    G B Γ (memoFilteredLeast C Base s) z ![ctx,ty,r] := by
  let L := memoFilteredLeast C Base s
  apply optionGraphCases L ![ctx,ty,r] (programGraph L z ![ctx,ty,r])
  · intro β j Δ _ no
    rw [programRename,tripleInputsRename,zRelabel]
    rw [tripleInputsRename] at no
    exact no
  · intro β j Δ k keep valid
    rw [tripleInputsRename] at valid
    have reversed := renameInto back j Δ keep
    rw [edgeRename] at reversed
    have moved := positive C Base s stable selected (ctx.relabel j) (ty.relabel j)
      (r.relabel j) (q.relabel j) k reversed valid
    have refused := renameInto held j Δ keep
    simp only [programRename,tripleInputsRename,zRelabel] at refused
    obtain ⟨bad⟩ := valueUnique L (suc k) z ![ctx.relabel j,ty.relabel j,q.relabel j] moved refused
    exact ⟨.explosion (sucNeZeroApply bad)⟩

theorem exact_FilteredMemoLeastPreserves : FilteredMemoLeastPreserves := by
  intro C Base s E reverse stable selected B α Γ ctx ty q r val edge held
  let L := memoFilteredLeast C Base s
  let goal := programGraph L val ![ctx,ty,r]
  have reversed := exact_OpenDualContextMemoReverse Base (typedMemoStage Base) reverse B α Γ ctx ty q r edge
  change G B Γ L val ![ctx,ty,r]
  apply optionGraphCases L ![ctx,ty,q] goal
  · intro β j Δ keep absent
    rw [tripleInputsRename] at absent
    have back := renameInto reversed j Δ keep
    rw [edgeRename] at back
    have stayed := remainsZero C Base s stable selected (ctx.relabel j) (ty.relabel j)
      (q.relabel j) (r.relabel j) back absent
    have active := renameInto (show G B Γ L val ![ctx,ty,q] from held) j Δ keep
    rw [programRename,tripleInputsRename] at active
    have same := valueUnique L z (val.relabel j) ![ctx.relabel j,ty.relabel j,q.relabel j] absent active
    simp only [goal,programRename,tripleInputsRename]
    exact outputTransport L z (val.relabel j) ![ctx.relabel j,ty.relabel j,r.relabel j] same stayed
  · intro β j Δ k keep valid
    rw [tripleInputsRename] at valid
    have arrow := renameInto edge j Δ keep
    rw [edgeRename] at arrow
    have stayed := positive C Base s stable selected (ctx.relabel j) (ty.relabel j)
      (q.relabel j) (r.relabel j) k arrow valid
    have active := renameInto (show G B Γ L val ![ctx,ty,q] from held) j Δ keep
    rw [programRename,tripleInputsRename] at active
    have same := valueUnique L (suc k) (val.relabel j) ![ctx.relabel j,ty.relabel j,q.relabel j] valid active
    simp only [goal,programRename,tripleInputsRename]
    exact outputTransport L (suc k) (val.relabel j) ![ctx.relabel j,ty.relabel j,r.relabel j] same stayed

theorem exact_FrameImageLeastTransfer : FrameImageLeastTransfer := by
  intro E L seed B α Γ stable ctx dst ty env q r a b value aq br moved observed
  have held := (exact_FrameImageObservationRead L seed B α Γ ctx dst ty env q a value aq).mp observed
  apply (exact_FrameImageObservationRead L seed B α Γ ctx dst ty env r b value br).mpr
  rcases moved with eq | edge
  · exact inputsTransport L value ![dst,ty,a] ![dst,ty,b]
      (fun i => Fin.cases ⟨refl dst⟩ (Fin.cases ⟨refl ty⟩ (Fin.cases eq (fun j => Fin.elim0 j))) i) held
  · exact stable B α Γ dst ty a b value edge held

#print axioms exact_FilteredMemoLeastPreserves
#print axioms exact_FrameImageLeastTransfer

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackImageLeastProofV1
