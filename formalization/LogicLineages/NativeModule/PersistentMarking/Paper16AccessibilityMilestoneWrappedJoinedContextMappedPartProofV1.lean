module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextMappedCutTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextAddressConsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedAddressPermutationProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralCountConsAgreementProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralCountAppendSwapProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralCountEquivalenceProof
import LogicLineages.PersistentMarking.NumberedWindowInternalDirectSourcePartitionRawGraphProof
import LogicLineages.PersistentMarking.NumberedWindowInternalScratchAppendOpenSyntaxProof

import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.SourceComputabilityCompletion.OriginalTypedArgumentObservationsAccumulatorQueryProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextMappedPartProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalApplicationCertificateConstructors (graph2)
open ID1Completion.InternalApplicationValidityStackAppend (append)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalListCodec (consCode)
open ID1Completion.InternalListCodecSupportProof (consGraph consGraphRename)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open ID1Completion.SourceComputabilityCompletion.OriginalTypedArgumentObservationsAccumulatorQueryProof (binaryCases)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalDirectSourcePartitionRawGraphProof (keepThrough)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalLiteralCountAppendCoreProof (appended)
open NumberedWindowInternalLiteralCountAppendSwapProof (exact_LiteralAppendSwap)
open NumberedWindowInternalLiteralCountConsAgreementProof (singletonAppend)
open NumberedWindowInternalLiteralCountEquivalenceProof (exact_LiteralObserverTransitivity)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalScratchAppendOpenTargets (appendGraph)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (childAddress addressSlots)
open Paper16AccessibilityMilestoneWrappedJoinedAddressPermutationProofV1 (exact_AddressSlotsRespectsPermutation)
open Paper16AccessibilityMilestoneWrappedJoinedContextAddressConsProofV1 (exact_OpenContextAddressCons)
open Paper16AccessibilityMilestoneWrappedJoinedContextMappedCutTargetsV2

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

theorem contextBinaryTape (a b : OTerm α) :
    (Fin.cons a (Fin.cons b Fin.elim0) : Fin 2 → OTerm α) = ![a,b] := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (fun k => Fin.elim0 k)) i

theorem contextMoveGraph2 {β : Type} (P : Program 2) (v a b : OTerm α)
    (j : α → β) (Δ : List (Formula β)) (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ)
    (held : D B Γ (programGraph P v ![a,b])) :
    D B Δ (programGraph P (v.relabel j) ![a.relabel j,b.relabel j]) := by
  simpa only [programRename,binaryInputsRename] using renameInto held j Δ keep

private theorem appendWithSingleton (before removedFront rest value : OTerm α) (goal : Formula α)
    (head : D B Γ (consGraph removedFront (suc value) rest))
    (compare : D B Γ (programGraph permutation (suc z) ![before,removedFront]))
    (use : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (single joined : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (consGraph single (suc (value.relabel j)) z) →
      D B Δ (appendGraph joined (rest.relabel j) single) →
      D B Δ (programGraph permutation (suc z) ![before.relabel j,joined]) →
      D B Δ (goal.relabel j)) : D B Γ goal := by
  apply binaryCases consCode (suc value) z goal
  intro β j Δ single keep singleGraph
  have cell : D B Δ (consGraph single (suc (value.relabel j)) z) := by
    simpa only [graph2,sucRelabel,zRelabel] using singleGraph
  apply binaryCases append (rest.relabel j) single (goal.relabel j)
  intro γ k Ω joined stay joinedGraph
  let n := k ∘ j
  have all := keepThrough j k keep stay
  have singleton := renameInto cell k Ω stay
  simp only [consGraphRename,sucRelabel,zRelabel,Term.relabel_relabel] at singleton
  have atFront := renameInto head n Ω all
  simp only [consGraphRename,sucRelabel] at atFront
  have firstAppend := singletonAppend (suc (value.relabel n)) (single.relabel k)
    (rest.relabel n) (removedFront.relabel n) singleton atFront
  have backAppend : D B Ω (appendGraph joined (rest.relabel n) (single.relabel k)) := by
    simpa only [appendGraph,graph2,contextBinaryTape,n,Term.relabel_relabel] using joinedGraph
  have back : D B Ω (appended (rest.relabel n) (single.relabel k) joined) := by
    simpa only [appendGraph,appended,contextBinaryTape] using backAppend
  have changeOrder := exact_LiteralAppendSwap (single.relabel k) (rest.relabel n)
    (removedFront.relabel n) joined firstAppend back
  have previous := contextMoveGraph2 permutation (suc z) before removedFront n Ω all compare
  simp only [sucRelabel,zRelabel] at previous
  rw [formulaRelabelComposition]
  exact use γ n Ω (single.relabel k) joined all singleton backAppend
    (exact_LiteralObserverTransitivity (before.relabel n) (removedFront.relabel n) joined previous changeOrder)

theorem exact_OpenMappedContextPart : OpenMappedContextPart := by
  intro L types B α Γ ctx seed source kept peeled value mappedSource mappedKept goal
    cell compare found whole rest use
  apply binaryCases (addressSlots L types) peeled ctx goal
  intro β j Δ mappedPeeled keep peeledGraph
  have newMap : D B Δ (programGraph (addressSlots L types) mappedPeeled ![peeled.relabel j,ctx.relabel j]) := by
    simpa only [graph2,contextBinaryTape] using peeledGraph
  have srcMap := contextMoveGraph2 (addressSlots L types) mappedSource source ctx j Δ keep whole
  have keptMap := contextMoveGraph2 (addressSlots L types) mappedKept kept ctx j Δ keep rest
  have child := contextMoveGraph2 (childAddress L types) (suc value) ctx seed j Δ keep found
  simp only [sucRelabel] at child
  have rawCons := renameInto cell j Δ keep
  rw [consGraphRename] at rawCons
  have before := exact_OpenContextAddressCons L types B β Δ (ctx.relabel j) (seed.relabel j)
    (peeled.relabel j) (kept.relabel j) (value.relabel j) mappedPeeled (mappedKept.relabel j)
    rawCons child newMap keptMap
  have atCut := contextMoveGraph2 permutation (suc z) source peeled j Δ keep compare
  simp only [sucRelabel,zRelabel] at atCut
  have perm := exact_AddressSlotsRespectsPermutation L types B β Δ (source.relabel j) (peeled.relabel j)
    (ctx.relabel j) (mappedSource.relabel j) mappedPeeled (by
      obtain ⟨a⟩ := atCut
      obtain ⟨b⟩ := srcMap
      obtain ⟨c⟩ := newMap
      simpa only [Paper16AccessibilityMilestoneWrappedJoinedAddressPermutationTargetsV1.addressPermutationReports,
        graph2,contextBinaryTape] using
        (Nonempty.intro (Derivation.conjunctionIntroduction a (Derivation.conjunctionIntroduction b c))))
  apply appendWithSingleton (mappedSource.relabel j) mappedPeeled (mappedKept.relabel j) (value.relabel j)
    (goal.relabel j) before perm
  intro γ k Ω single joined stay chosen appended observed
  rw [formulaRelabelComposition]
  exact use γ (k ∘ j) Ω single joined (keepThrough j k keep stay)
    (by simpa only [Term.relabel_relabel] using chosen)
    (by simpa only [Term.relabel_relabel] using appended)
    (by simpa only [Term.relabel_relabel] using observed)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextMappedPartProofV1

#print axioms LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextMappedPartProofV1.exact_OpenMappedContextPart
