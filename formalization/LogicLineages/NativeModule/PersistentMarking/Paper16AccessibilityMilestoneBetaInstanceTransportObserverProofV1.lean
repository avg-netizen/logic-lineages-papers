module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportObserverTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLeastOnMembersProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLeastOnMinimumProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRoundObservationChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRoundObservationSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseDecodeSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseOpenRoundsChecks
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportObserverProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralPackedLeastOnProof (membersAtSeedOn)
open NumberedWindowInternalLiteralLeastOnMembersProof (exact_OpenLeastOnActualMembers leastOnRename)
open NumberedWindowInternalLiteralLeastOnMinimumProof (exact_OpenLeastOnSelected)
open NumberedWindowInternalSparseRoundObservationTargets (source observed)
open NumberedWindowInternalSparseRoundObservationSyntaxProof (sourceRename observedRename)
open NumberedWindowInternalSparseRoundObservationChecks (exact_RoundObservation)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof (graphRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename quadInputsRename)
open NumberedWindowInternalSparseDecodeSyntaxProof (unaryInputsRename)
open NumberedWindowInternalSparseDirectedRounds (members membersTape poolLength)
open NumberedWindowInternalSparseOpenRoundsChecks (exact_OpenMembersAtLength)
open NumberedWindowInternalSparseCoverScratch (scratchVertices)
open Paper16AccessibilityMilestoneBetaInstanceTransportObserverTargetsV1

attribute [local irreducible] programGraph

private abbrev D (B : Positive (Fin 1)) {α : Type} (Γ : List (Formula α)) (f : Formula α) :=
  Nonempty (Derivation B Γ f)

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem lookupObservation (E : Program 4) (M : Program 5)
    (ctx ty dom cod arg seed selected value vertices pool : OTerm α)
    (initial : D B Γ (source E M ctx ty dom cod arg seed value))
    (hit : D B Γ (memberGraph pool selected))
    (computed : D B Γ (programGraph (members E) pool (membersTape vertices ctx ty seed))) :
    D B Γ (observed M ctx dom cod arg selected value) := by
  apply programCases poolLength ![vertices] _
  intro β j Δ fuel keep length
  rw [observedRename]
  rw [unaryInputsRename] at length
  have lifted := renameInto initial j Δ keep
  rw [sourceRename] at lifted
  have target := renameInto hit j Δ keep
  rw [graphRename] at target
  have mem := renameInto computed j Δ keep
  simp only [programRename,membersTape,quadInputsRename] at mem
  obtain ⟨atLength⟩ := exact_OpenMembersAtLength E B β Δ (pool.relabel j) fuel
    (vertices.relabel j) (ctx.relabel j) (ty.relabel j) (seed.relabel j)
  obtain ⟨inductionRule⟩ := exact_RoundObservation E M B β Δ fuel (vertices.relabel j)
    (ctx.relabel j) (ty.relabel j) (seed.relabel j) (pool.relabel j) (selected.relabel j)
    (value.relabel j) (dom.relabel j) (cod.relabel j) (arg.relabel j)
  obtain ⟨length⟩ := length
  obtain ⟨mem⟩ := mem
  obtain ⟨target⟩ := target
  obtain ⟨lifted⟩ := lifted
  have rounds := Derivation.implicationElimination
    (Derivation.conjunctionLeft (Derivation.implicationElimination atLength length)) mem
  exact ⟨Derivation.implicationElimination inductionRule
    (Derivation.conjunctionIntroduction lifted (Derivation.conjunctionIntroduction rounds target))⟩

private theorem observePool (C : Program 3) (E : Program 4) (s : Settings) (M : Program 5)
    (ctx ty dom cod arg seed selected value pool : OTerm α)
    (initial : D B Γ (source E M ctx ty dom cod arg seed value))
    (hit : D B Γ (memberGraph pool selected))
    (pooled : D B Γ (programGraph (membersAtSeedOn C E s) pool ![ctx,ty,seed])) :
    D B Γ (observed M ctx dom cod arg selected value) := by
  apply programCases (scratchVertices C s) ![seed] _
  intro β j Δ vertices keep described
  rw [observedRename]
  rw [unaryInputsRename] at described
  have lifted := renameInto initial j Δ keep
  rw [sourceRename] at lifted
  have target := renameInto hit j Δ keep
  rw [graphRename] at target
  have stored := renameInto pooled j Δ keep
  rw [programRename,tripleInputsRename] at stored
  have rounds := exact_OpenLeastOnActualMembers C E s (ctx.relabel j) (ty.relabel j)
    (seed.relabel j) vertices (pool.relabel j) described stored
  exact lookupObservation E M (ctx.relabel j) (ty.relabel j) (dom.relabel j) (cod.relabel j)
    (arg.relabel j) (seed.relabel j) (selected.relabel j) (value.relabel j)
    vertices (pool.relabel j) lifted target rounds

theorem exact_ParametricLeastObservation : ParametricLeastObservation := by
  intro C E s M B α Γ ctx ty dom cod arg seed selected value initial least
  apply programCases (membersAtSeedOn C E s) ![ctx,ty,seed] _
  intro β j Δ pool keep computed
  rw [observedRename]
  rw [tripleInputsRename] at computed
  have starting := renameInto initial j Δ keep
  rw [sourceRename] at starting
  have picked := renameInto least j Δ keep
  rw [leastOnRename] at picked
  have contained := exact_OpenLeastOnSelected C E s (ctx.relabel j) (ty.relabel j)
    (seed.relabel j) pool (selected.relabel j) picked computed
  exact observePool C E s M (ctx.relabel j) (ty.relabel j) (dom.relabel j)
    (cod.relabel j) (arg.relabel j) (seed.relabel j) (selected.relabel j)
    (value.relabel j) pool starting contained computed

#print axioms exact_ParametricLeastObservation

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportObserverProofV1
