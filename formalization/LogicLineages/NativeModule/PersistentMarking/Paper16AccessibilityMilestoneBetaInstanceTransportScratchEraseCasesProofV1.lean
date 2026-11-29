module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchEraseCasesTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralScratchEraseChildQueriesProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralScratchEraseCoordinatesProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralScratchEraseZeroIdentityProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralScratchEraseZeroKeepProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralScratchEraseFoundProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralScratchEraseBranchResidualProof
import LogicLineages.PersistentMarking.NumberedWindowInternalScratchQueryCasesProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionEqualityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalPairingOrderArithmeticProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSourceInversionSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchEraseCasesProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalApplicationCertificateConstructors (graph2)
open ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof (graph2Rename)
open ID1Completion.InternalGraphCompositionEqualityProof (graphInputTransport)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalControlGraphSupportProof (headTransport)
open ID1Completion.InternalListCodec (consCode)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open ID1Completion.InternalOriginalPairingOrderArithmeticProof (formulaCases withHyp)
open ID1Completion.InternalSourceInversionSupportProof (onEquality)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn sucRelabel zRelabel eqnRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (symm trans sucNeZeroApply)
open ID1Completion.InternalBetaTotalityProof (disjunctionElimination)
open ID1Completion.InternalPairing (pairing)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalScratchQueryCasesProof (queryCases notRename)
open NumberedWindowInternalLiteralScratchErase (state)
open NumberedWindowInternalLiteralScratchEraseCoordinatesProof (nilCoordinates)
open NumberedWindowInternalLiteralScratchEraseChildQueriesProof (queries recover)
open NumberedWindowInternalLiteralScratchEraseZeroIdentityProof (exactZeroIdentity)
open NumberedWindowInternalLiteralScratchEraseBranchResidualProof (headRemoved tailRemoved)
open NumberedWindowInternalLiteralScratchEraseZeroKeepProof (keepSame)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchEraseCasesTargetsV1

attribute [local irreducible] programGraph

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

theorem scratchEraseHitRename {α β : Type} (raw needle code rest : OTerm α) (j : α → β) :
    (scratchEraseHit raw needle code rest).relabel j =
      scratchEraseHit (raw.relabel j) (needle.relabel j) (code.relabel j) (rest.relabel j) := by
  simp only [scratchEraseHit,ID1Completion.InternalRecursionGraphStepSyntaxProof.conjunctionRename,
    graph2Rename,sucRelabel,zRelabel]

private theorem retapeCell (raw head tail needle rest : OTerm α)
    (cell : D B Γ (consGraph raw head tail))
    (h : D B Γ (eqn head needle)) (t : D B Γ (eqn tail rest)) :
    D B Γ (consGraph raw needle rest) := by
  unfold consGraph programGraph at cell ⊢
  apply graphInputTransport B α 2 Γ _ raw ![head,tail] ![needle,rest] _ cell
  intro i
  rw [onEquality]
  exact Fin.cases h (Fin.cases t (fun j => Fin.elim0 j)) i

private theorem sourceCases (raw needle code rest head tail subCode flag subRest : OTerm α) (goal : Formula α)
    (whole : D B Γ (scratchEraseHit raw needle code rest))
    (cell : D B Γ (consGraph raw head tail))
    (child : D B Γ (graph2 state subCode tail needle))
    (pair : D B Γ (graph2 pairing subCode flag subRest))
    (hit : ∀ Δ : List (Formula α), (∀ f ∈ Γ, f ∈ Δ) →
      D B Δ (consGraph raw needle rest) → D B Δ goal)
    (kept : ∀ Δ : List (Formula α), (∀ f ∈ Γ, f ∈ Δ) →
      D B Δ (consGraph raw head tail) → D B Δ (consGraph rest head subRest) →
      D B Δ (scratchEraseHit tail needle subCode subRest) → D B Δ goal) :
    D B Γ goal := by
  obtain ⟨observed⟩ := whole
  have full : D B Γ (graph2 state code raw needle) := ⟨Derivation.conjunctionLeft observed⟩
  have packed : D B Γ (graph2 pairing code (suc z) rest) := ⟨Derivation.conjunctionRight observed⟩
  let E := eqn flag z
  let C := eqn flag (suc z)
  obtain ⟨stateFlags⟩ := NumberedWindowInternalLiteralScratchEraseFoundProof.actualResult tail needle
    subCode flag subRest child pair
  have flags : Derivation B Γ (E ⊔ C) := Derivation.conjunctionLeft stateFlags
  have atHead : D B (E :: Γ) goal := by
    let P := eqn head needle
    have e : D B (E :: Γ) E := ⟨Derivation.hypothesis List.mem_cons_self⟩
    have basePair := headTransport pairing subCode flag z ![subRest] e (withHyp pair E)
    have unchanged := exactZeroIdentity tail needle subCode flag subRest
      (withHyp child E) (withHyp pair E) e
    apply formulaCases P goal
    · have matchesHead : D B (P :: E :: Γ) P := ⟨Derivation.hypothesis List.mem_cons_self⟩
      have original := withHyp (withHyp cell E) P
      obtain ⟨selected⟩ := headRemoved raw head tail needle subCode subRest code (suc z) rest
        original (withHyp (withHyp child E) P) (withHyp basePair P) matchesHead
        (withHyp (withHyp full E) P) (withHyp (withHyp packed E) P)
      obtain ⟨oldTail⟩ := withHyp unchanged P
      have remaining : D B (P :: E :: Γ) (eqn tail rest) :=
        ⟨symm (trans (Derivation.conjunctionRight selected) oldTail)⟩
      exact hit _ (fun _ mem => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem))
        (retapeCell raw head tail needle rest original matchesHead remaining)
    · have different : D B (P.not :: E :: Γ) P.not := ⟨Derivation.hypothesis List.mem_cons_self⟩
      obtain ⟨refuted⟩ := keepSame raw head tail needle subCode subRest code (suc z) rest
        (withHyp (withHyp cell E) P.not) (withHyp (withHyp child E) P.not) (withHyp basePair P.not)
        (withHyp unchanged P.not) different (withHyp (withHyp full E) P.not)
        (withHyp (withHyp packed E) P.not)
      exact ⟨Derivation.explosion (sucNeZeroApply (Derivation.conjunctionLeft refuted))⟩
  have atTail : D B (C :: Γ) goal := by
    have e : D B (C :: Γ) C := ⟨Derivation.hypothesis List.mem_cons_self⟩
    have yes := headTransport pairing subCode flag (suc z) ![subRest] e (withHyp pair C)
    have origin := withHyp cell C
    have recursive := withHyp child C
    obtain ⟨branches⟩ := tailRemoved raw head tail needle subCode subRest code (suc z) rest
      origin recursive yes (withHyp full C) (withHyp packed C)
    obtain ⟨q⟩ := recursive
    obtain ⟨p⟩ := yes
    exact kept _ (fun _ mem => List.mem_cons_of_mem _ mem) origin
      ⟨Derivation.conjunctionRight branches⟩ ⟨Derivation.conjunctionIntroduction q p⟩
  obtain ⟨h⟩ := atHead
  obtain ⟨t⟩ := atTail
  exact ⟨disjunctionElimination flags (Derivation.implicationIntroduction h)
    (Derivation.implicationIntroduction t)⟩

theorem exact_ScratchEraseCases : ScratchEraseCases := by
  intro B α Γ raw needle code rest goal seen hit tailCase
  let E := eqn raw z
  apply formulaCases E goal
  · obtain ⟨active⟩ := withHyp seen E
    let Δ := E :: Γ
    have empty : D B Δ E := ⟨Derivation.hypothesis List.mem_cons_self⟩
    have root := headTransport state code raw z ![needle] empty ⟨Derivation.conjunctionLeft active⟩
    obtain ⟨nil⟩ := nilCoordinates needle code (suc z) rest root ⟨Derivation.conjunctionRight active⟩
    exact ⟨Derivation.explosion (sucNeZeroApply (Derivation.conjunctionLeft nil))⟩
  · apply queryCases queries ![raw,needle] goal
    intro β j ys Δ keep reports
    simp only [binaryInputsRename] at reports
    let N := E.not
    have neq : D B (N :: Γ) N := ⟨Derivation.hypothesis List.mem_cons_self⟩
    have no := renameInto neq j Δ keep
    simp only [N,E,notRename,eqnRelabel,zRelabel] at no
    have source := renameInto (withHyp seen N) j Δ keep
    rw [scratchEraseHitRename] at source
    obtain ⟨cell,child,paired⟩ := recover (raw.relabel j) (needle.relabel j) ys no reports
    apply sourceCases (raw.relabel j) (needle.relabel j) (code.relabel j) (rest.relabel j)
      (ys 0) (ys 1) (ys 2) (ys 3) (ys 4) (goal.relabel j) source cell child paired
    · intro Θ extend physical
      exact hit β j Θ (fun f mem => extend _ (keep f (List.mem_cons_of_mem _ mem))) physical
    · intro Θ extend physical remaining childFound
      exact tailCase β j Θ (ys 0) (ys 1) (ys 2) (ys 4)
        (fun f mem => extend _ (keep f (List.mem_cons_of_mem _ mem))) physical remaining childFound

#print axioms exact_ScratchEraseCases

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchEraseCasesProofV1
