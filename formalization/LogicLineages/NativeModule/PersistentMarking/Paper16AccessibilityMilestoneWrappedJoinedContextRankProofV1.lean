module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextRankTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedConstructorRankProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedLowerCoordinatesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeTermImageFrameProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatCountdownSyntaxProofV3
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectSelectorsProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextRankProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z sucRelabel eqnRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalAtomicRefinementObjectSelectorsProof (literalAddress)
open NumberedWindowInternalCoverSelectedValidityTargets (header headerAt)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalFreshProbeParsedEmitter (rawLeast)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalNeutralFactsTargets (atom)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneConstructorCoordinatesProofV1 (exact_HeadFromHeader)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (rankTable rankDispatch headCode constructorHead)
open Paper16AccessibilityMilestoneStructuralStackExchangeTermImageFrameProofV1 (packedEndpointRename)
open Paper16AccessibilityMilestoneStructuralStackExchangeTermScopeTargetsV1 (packedEndpoint)
open Paper16AccessibilityMilestoneWrappedJoinedConstructorRankProofV2 (exact_CommonConstructorRankAtLeast)
open Paper16AccessibilityMilestoneWrappedJoinedContextRankTargetsV1
open Paper16AccessibilityMilestoneWrappedJoinedLowerCoordinatesProofV1 (exact_SharedConstructorRankReports)
open Paper16AccessibilityMilestoneWrappedJoinedStatCountdownSyntaxProofV3 (addressRename)

attribute [local irreducible] programGraph rankDispatch headCode header constructorHead

private def RankAdvance (L : Program 3) (rows : List (Nat × Nat))
    (tag arity : Nat) : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (c t raw selected rank : OTerm α) (fields : List (OTerm α)),
    fields.length = arity →
    D B Γ (eqn raw (packedEndpoint tag fields)) →
    D B Γ (unary (rankDispatch rows) rank (addressTerm c t raw)) →
    D B Γ (programGraph L (suc selected) ![c,t,raw]) →
    D B Γ (headerAt tag arity selected) ∧
      D B Γ (unary (rankDispatch rows) rank (addressTerm c t selected))

private theorem constructorAtSelected
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx ty selected : OTerm α) (tag arity : Nat)
    (licensed : (tag,arity) ∈ [(4,2),(5,5)])
    (held : D B Γ (headerAt tag arity selected)) :
    D B Γ (unary constructorHead (suc z) (addressTerm ctx ty selected)) := by
  let address := addressTerm ctx ty selected
  have raw : D B Γ (programGraph rawLeast selected ![address]) := by
    change D B Γ (unary rawLeast selected address)
    exact (literalAddress (body := B) (Γ := Γ) ctx ty selected).2.2.2
  change D B Γ (atom constructorHead address)
  exact exact_HeadFromHeader B α Γ address selected tag arity licensed raw held

set_option diagnostics true in
set_option maxHeartbeats 900000 in
private theorem advanceRenamedRank (L : Program 3) (rows : List (Nat × Nat))
    (tag arity : Nat) (advance : RankAdvance L rows tag arity)
    (B : Positive (Fin 1)) (α β : Type) (Γ : List (Formula α)) (Δ : List (Formula β))
    (j : α → β) (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ)
    (ctx ty raw selected : OTerm α) (rank : OTerm β) (fields : List (OTerm α))
    (length : fields.length = arity)
    (shape : D B Γ (eqn raw (packedEndpoint tag fields)))
    (least : D B Γ (programGraph L (suc selected) ![ctx,ty,raw]))
    (origin : D B Δ (unary (rankDispatch rows) rank ((addressTerm ctx ty raw).relabel j))) :
    D B Δ (headerAt tag arity (selected.relabel j)) ∧
      D B Δ (unary (rankDispatch rows) rank (addressTerm (ctx.relabel j) (ty.relabel j) (selected.relabel j))) := by
  let terms := fields.map (fun v => v.relabel j)
  have size : terms.length = arity := by simpa only [terms,List.length_map] using length
  have form := renameInto shape j Δ keep
  rw [eqnRelabel,packedEndpointRename] at form
  have point := renameInto least j Δ keep
  rw [programRename,tripleInputsRename,sucRelabel] at point
  rw [addressRename] at origin
  exact advance B β Δ (ctx.relabel j) (ty.relabel j) (raw.relabel j) (selected.relabel j)
    rank terms size form origin point

set_option diagnostics true in
set_option maxHeartbeats 900000 in
private theorem selectedRankPair (L : Program 3) (rows : List (Nat × Nat))
    (tag arity : Nat) (licensed : (tag,arity) ∈ [(4,2),(5,5)])
    (advance : RankAdvance L rows tag arity)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx ty q r a b head : OTerm α) (xs ys : List (OTerm α)) (goal : Formula α)
    (xLength : xs.length = arity) (yLength : ys.length = arity)
    (xShape : D B Γ (eqn q (packedEndpoint tag xs)))
    (yShape : D B Γ (eqn r (packedEndpoint tag ys)))
    (xHead : D B Γ (unary headCode head (addressTerm ctx ty q)))
    (yHead : D B Γ (unary headCode head (addressTerm ctx ty r)))
    (qa : D B Γ (programGraph L (suc a) ![ctx,ty,q]))
    (rb : D B Γ (programGraph L (suc b) ![ctx,ty,r]))
    (use : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (rank : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      D B Δ (unary (rankDispatch rows) rank (addressTerm (ctx.relabel j) (ty.relabel j) (a.relabel j))) →
      D B Δ (unary (rankDispatch rows) rank (addressTerm (ctx.relabel j) (ty.relabel j) (b.relabel j))) →
      D B Δ (unary constructorHead (suc z) (addressTerm (ctx.relabel j) (ty.relabel j) (b.relabel j))) →
      D B Δ (goal.relabel j)) : D B Γ goal := by
  let x := addressTerm ctx ty q
  let y := addressTerm ctx ty r
  apply exact_SharedConstructorRankReports rows B α Γ x y head goal xHead yHead
  intro β j Δ rank keep m n
  have before := advanceRenamedRank L rows tag arity advance B α β Γ Δ j keep
    ctx ty q a rank xs xLength xShape qa m
  have after := advanceRenamedRank L rows tag arity advance B α β Γ Δ j keep
    ctx ty r b rank ys yLength yShape rb n
  exact use β j Δ rank keep before.2 after.2
    (constructorAtSelected B β Δ (ctx.relabel j) (ty.relabel j) (b.relabel j)
      tag arity licensed after.1)

set_option maxHeartbeats 900000 in
theorem exact_OpenContextSelectedRanks : OpenContextSelectedRanks := by
  intro S K F Decl DA R TV HV fallback s Pl Tg base V Va H Pex X baseM C Base L headers
    B α Γ tag arity ctx ty q r a b head xs ys goal licensed
  exact selectedRankPair L (rankTable S K) tag arity licensed
    (exact_CommonConstructorRankAtLeast S K F Decl DA R TV HV fallback headers tag arity licensed).2
    B α Γ ctx ty q r a b head xs ys goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextRankProofV1

#print axioms LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextRankProofV1.exact_OpenContextSelectedRanks
