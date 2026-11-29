module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeParallelSlotMinimumTargetsV3
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportFilteredLeastProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierShapeLeafProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleTypedParallelInductionScopeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeParallelAnnotationProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeJoinedLeastProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackImageApplicationProofV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLeastOnFixedPointProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypedMemoChildClosedProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePassWindowSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalOrderSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

/-! Frozen target SHA-256 `e56d84692d03d3b856e420e72f6cc8116ee257ef6a46999feb671d451657006e`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeParallelSlotMinimumProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalOriginalOrderSyntaxProof (orderRename)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel z suc zRelabel sucRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralLeastOnFixedPointProof (casesLeastOn)
open NumberedWindowInternalLiteralTypedMemoChildClosedProof (typedPairRename)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePassWindowSyntaxProof (windowRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportFilteredLeastProofV1 (exact_FilteredLeastProjection)
open Paper16AccessibilityMilestoneCarrierShapeLeafProofV2 (exact_UnitAuxSyntaxHeaders)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneCommonTupleTypedParallelInductionScopeProofV1
  (typedParallelBelowRename exact_PreviousTypedParallelLeast)
open Paper16AccessibilityMilestoneSharedExchangeHeterogeneousMatrixTargetsV1 (imageRelation)
open Paper16AccessibilityMilestoneSharedExchangeParallelAnnotationProofV1 (exact_OpenParallelCoherentTypeAgree)
open Paper16AccessibilityMilestoneSharedExchangeParallelSlotMinimumTargetsV3
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1 (exchangeImageGraphRename)
open Paper16AccessibilityMilestoneStructuralStackExchangeInductionTargetsV1 (imageExchange)
open Paper16AccessibilityMilestoneStructuralStackExchangeJoinedLeastProofV1 (exact_JoinedStructuralLeastLaws)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)
open Paper16AccessibilityMilestoneStructuralStackImageApplicationProofV2 (exact_JoinedWindowMinimum)
open Paper16AccessibilityMilestoneStructuralStackMatrixBoundTargetsV2 (stackMatrixBound)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem moveType (P : Program 3) (v ctx ty alt a : OTerm α)
    (same : D B Γ (eqn ty alt)) (report : G B Γ P v ![ctx,ty,a]) :
    G B Γ P v ![ctx,alt,a] :=
  inputsTransport P v ![ctx,ty,a] ![ctx,alt,a]
    (fun i => Fin.cases ⟨refl ctx⟩
      (Fin.cases same (Fin.cases ⟨refl a⟩ (fun k => Fin.elim0 k))) i) report

private theorem moveWindowType (Q : Program 3) (ctx ty alt a : OTerm α)
    (same : D B Γ (eqn ty alt)) (report : D B Γ (windowAt Q ctx ty a)) :
    D B Γ (windowAt Q ctx alt a) :=
  moveType Q (suc z) ctx ty alt a same report

set_option maxHeartbeats 1000000 in
theorem exact_OpenEarlierParallelSlotMinimum : OpenEarlierParallelSlotMinimum := by
  intro S K F Decl DA R TV HV fallback s Pl Tg base V Va H Pex X baseM C Q Base E L cv i U
    decl headers B α Γ ctx leftTy rightTy a b parent goal before small leftQ rightQ relation use
  let Raw := imageExchange Pex true
  have same := exact_OpenParallelCoherentTypeAgree s F Decl DA R TV HV baseM (stackMatrixBound H)
    (exact_UnitAuxSyntaxHeaders V TV headers) B α Γ ctx a b leftTy rightTy relation leftQ rightQ
  have existsA := exact_JoinedWindowMinimum s base Tg V TV baseM E B α Γ ctx leftTy a leftQ
  apply casesLeastOn C E s ctx leftTy a goal existsA
  intro β j Δ common keep aMin
  let c := ctx.relabel j
  let t := leftTy.relabel j
  let u := rightTy.relabel j
  let x := a.relabel j
  let y := b.relabel j
  let key := parent.relabel j
  have typeEq := renameInto same j Δ keep
  simp only [eqnRelabel] at typeEq
  have earlier := renameInto before j Δ keep
  simp only [typedParallelBelowRename] at earlier
  have rank := renameInto small j Δ keep
  simp only [orderRename,typedPairRename] at rank
  have left := renameInto leftQ j Δ keep
  have right := renameInto rightQ j Δ keep
  simp only [windowRename] at left right
  have aligned := moveWindowType Q c u t y (typeEq.map symm) right
  have edge := renameInto relation j Δ keep
  simp only [imageRelation,exchangeImageGraphRename,sucRelabel,zRelabel] at edge
  have reports := (exact_JoinedStructuralLeastLaws s Pex base Tg V TV fallback).2.2.2
  have aReport : G B Δ L (suc common) ![c,t,x] := reports B β Δ c t x common aMin
  have atLeft := exact_PreviousTypedParallelLeast Q L Raw B β Δ key c t x y common
    rank earlier left aligned edge aReport
  have bReport := moveType L (suc common) c t u y typeEq atLeft
  have bMin := exact_FilteredLeastProjection C Base s B β Δ c u y common bReport
  exact use β j Δ common keep typeEq aMin bMin aReport bReport

#print axioms exact_OpenEarlierParallelSlotMinimum

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeParallelSlotMinimumProofV1
