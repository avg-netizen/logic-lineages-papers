module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeIndexedScratchMapTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeIndexedScratchMapScopeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapCasesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalOriginEmptyRemovedProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListCodecDecompositionSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.SourceComputabilityCompletion.OriginalVariableDecoderDropProof

/-! Frozen target SHA-256 `1576af7fa7ff2b6e84447d9e6553ac46d76116033ed97b8c3ab084fa58a1b430`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeIndexedScratchMapProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalControlGraphSupportProof (programRename outputTransport valueUnique)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalListCodecSupportProof (consGraph consGraphRename consDestruction consResult)
open ID1Completion.InternalListCodecDecompositionSupportProof (nonzeroRename)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalRawListRecursion (drop lookup)
open ID1Completion.InternalRawListRecursionSupportProof (lookupValue consHead)
open ID1Completion.InternalRawListRecursionSyntaxProof (dropGraph dropRename lookupGraph lookupRename)
open ID1Completion.InternalRecursionGraphStepSyntaxProof (conjunctionRename)
open ID1Completion.InternalTagArithmeticSupportProof (refl sucNeZero sucNeZeroApply)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn z suc zRelabel sucRelabel)
open ID1Completion.SourceComputabilityCompletion.OriginalVariableDecoderDropProof (dropNil dropConsBackward)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalOriginEmptyRemovedProof (exact_OpenScratchNonzeroCases)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapCasesProofV1 (exact_ScratchMapConsCases)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapTargetsV1 (scratchMap)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneSharedExchangeIndexedScratchMapScopeProofV1
open Paper16AccessibilityMilestoneSharedExchangeIndexedScratchMapTargetsV1
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andI andL andR hyp impI wk)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem sourcePositive (index source tail : OTerm α)
    (h : D B Γ (dropGraph (suc tail) index source)) :
    D B Γ ((eqn source z).not) := by
  let same := eqn source z
  have zero : D B (same :: Γ) (dropGraph (suc tail) index z) := by
    apply inputsTransport drop (suc tail) ![index,source] ![index,z] _ (wk h)
    intro i
    exact Fin.cases ⟨refl _⟩ (Fin.cases (show D B (same :: Γ) same from hyp) (fun k => Fin.elim0 k)) i
  have impossible := valueUnique drop (suc tail) z ![index,z] zero (dropNil index)
  exact impI (impossible.map sucNeZeroApply)

theorem exact_IndexedScratchMapStep : IndexedScratchMapStep := by
  intro F B α Γ arg depth index source mapped tail target previous facts
  let goal := indexedMapConclusion F arg depth tail target
  have positive := sourcePositive (suc index) source tail (andL (andR facts))
  apply exact_OpenScratchNonzeroCases B α Γ source goal positive
  intro β j Δ h t keep sourceCell
  let arg' := arg.relabel j
  let depth' := depth.relabel j
  let index' := index.relabel j
  let source' := source.relabel j
  let mapped' := mapped.relabel j
  let tail' := tail.relabel j
  let target' := target.relabel j
  have ready : D B Δ (indexedMapFacts F arg' depth' (suc index') source' mapped' tail' target') := by
    simpa only [indexedMapFactsRename,sucRelabel] using renameInto facts j Δ keep
  have earlier := renameInto previous j Δ keep
  rw [indexedMapsAtRename] at earlier
  simp only [goal,indexedMapConclusionRename]
  apply exact_ScratchMapConsCases F B β Δ source' arg' depth' h t mapped'
    (indexedMapConclusion F arg' depth' tail' target') sourceCell (andL ready)
  intro γ k Ω mappedHead mappedTail stay _ mapTail mappedCell
  have follow := renameInto ready k Ω stay
  simp only [indexedMapFactsRename,sucRelabel] at follow
  have sourceCell' := renameInto sourceCell k Ω stay
  rw [consGraphRename] at sourceCell'
  have earlier' := renameInto earlier k Ω stay
  rw [indexedMapsAtRename] at earlier'
  have sourceDrop := dropConsBackward (suc (tail'.relabel k)) (index'.relabel k)
    (source'.relabel k) (h.relabel k) (t.relabel k) sourceCell' (andL (andR follow))
  have targetDrop := dropConsBackward (target'.relabel k) (index'.relabel k)
    (mapped'.relabel k) mappedHead mappedTail mappedCell (andR (andR follow))
  simp only [indexedMapConclusionRename]
  exact exact_ApplyIndexedMapsAt F (arg'.relabel k) (depth'.relabel k) (index'.relabel k)
    (t.relabel k) mappedTail (tail'.relabel k) (target'.relabel k) earlier'
    (andI mapTail (andI sourceDrop targetDrop))

theorem exact_OpenIndexedScratchMapSuffix : OpenIndexedScratchMapSuffix :=
  exact_OpenIndexedScratchMapSuffixFromStep exact_IndexedScratchMapStep

private def chosenResult (F : Program 3) (arg depth picked image target : OTerm α) : Formula α :=
  programGraph F image ![arg,depth,picked] ⊓ (eqn target z).not

private theorem chosenRename {β : Type} (F : Program 3) (arg depth picked image target : OTerm α) (j : α → β) :
    (chosenResult F arg depth picked image target).relabel j =
      chosenResult F (arg.relabel j) (depth.relabel j) (picked.relabel j) (image.relabel j) (target.relabel j) := by
  simp only [chosenResult,conjunctionRename,programRename,tripleInputsRename,nonzeroRename]

theorem exact_OpenIndexedScratchMapChoice : OpenIndexedScratchMapChoice := by
  intro F B α Γ arg depth index source mapped tail target picked image facts src dst
  let goal := chosenResult F arg depth picked image target
  let indexSuffix := exact_OpenIndexedScratchMapSuffix F B α Γ arg depth index source mapped tail target facts
  apply exact_OpenScratchNonzeroCases B α Γ (suc tail) goal ⟨sucNeZero tail⟩
  intro β j Δ head rest keep cell
  let a := arg.relabel j
  let d := depth.relabel j
  let n := index.relabel j
  let s := source.relabel j
  let m := mapped.relabel j
  let t := tail.relabel j
  let u := target.relabel j
  let p := picked.relabel j
  let q := image.relabel j
  have sourceCell : D B Δ (consGraph (suc t) head rest) := by
    simpa only [sucRelabel] using cell
  have onSuffix := renameInto indexSuffix j Δ keep
  rw [indexedMapConclusionRename] at onSuffix
  have sourceAt := renameInto src j Δ keep
  have mappedAt := renameInto dst j Δ keep
  simp only [lookupRename] at sourceAt mappedAt
  have reports : D B Δ (indexedMapFacts F a d n s m t u) := by
    simpa only [indexedMapFactsRename] using renameInto facts j Δ keep
  simp only [goal,chosenRename]
  apply exact_ScratchMapConsCases F B β Δ (suc t) a d head rest u (chosenResult F a d p q u) sourceCell onSuffix
  intro γ k Ω h' t' stay headMapped _ targetCell
  have sourceCell' := renameInto sourceCell k Ω stay
  simp only [consGraphRename,sucRelabel] at sourceCell'
  have all := renameInto reports k Ω stay
  rw [indexedMapFactsRename] at all
  have before := renameInto sourceAt k Ω stay
  have after := renameInto mappedAt k Ω stay
  simp only [lookupRename] at before after
  let a' := a.relabel k
  let d' := d.relabel k
  let n' := n.relabel k
  let s' := s.relabel k
  let m' := m.relabel k
  let p' := p.relabel k
  let q' := q.relabel k
  let sourceAtHead := lookupValue (head.relabel k) n' s' (suc (t.relabel k))
    (andL (andR all)) (consHead (suc (t.relabel k)) (head.relabel k) (rest.relabel k) sourceCell')
  let imageAtHead := lookupValue h' n' m' (u.relabel k) (andR (andR all))
    (consHead (u.relabel k) h' t' targetCell)
  have inEq := valueUnique lookup (head.relabel k) p' ![n',s'] sourceAtHead before
  have outEq := valueUnique lookup h' q' ![n',m'] imageAtHead after
  have moved : D B Ω (programGraph F h' ![a',d',p']) := by
    apply inputsTransport F h' ![a',d',head.relabel k] ![a',d',p'] _ headMapped
    intro i
    exact Fin.cases ⟨refl _⟩ (Fin.cases ⟨refl _⟩ (Fin.cases inEq (fun k => Fin.elim0 k))) i
  have real := outputTransport F h' q' ![a',d',p'] outEq moved
  have positive := andR (andR (consDestruction (u.relabel k) h' t' targetCell))
  simpa only [chosenRename,chosenResult,conjunctionRename,programRename,tripleInputsRename,nonzeroRename,
    a',d',p',q'] using andI real positive

#print axioms exact_IndexedScratchMapStep
#print axioms exact_OpenIndexedScratchMapSuffix
#print axioms exact_OpenIndexedScratchMapChoice

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeIndexedScratchMapProofV1
