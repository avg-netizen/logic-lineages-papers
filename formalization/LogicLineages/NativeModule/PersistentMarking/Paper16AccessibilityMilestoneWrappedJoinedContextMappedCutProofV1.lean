module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextMappedCutTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextFocusCutSyntaxProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextMappedPartProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalDirectSourcePartitionRawGraphProof
import LogicLineages.PersistentMarking.NumberedWindowInternalScratchAppendOpenSyntaxProof

import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.SourceComputabilityCompletion.OriginalTypedArgumentObservationsAccumulatorQueryProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextMappedCutProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalApplicationCertificateConstructors (graph2)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalListCodecSupportProof (consGraph consGraphRename)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open ID1Completion.SourceComputabilityCompletion.OriginalTypedArgumentObservationsAccumulatorQueryProof (binaryCases)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalDirectSourcePartitionRawGraphProof (keepThrough)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalScratchAppendOpenTargets (appendGraph)
open NumberedWindowInternalScratchAppendOpenSyntaxProof (appendRename)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (childAddress addressSlots)
open Paper16AccessibilityMilestoneWrappedJoinedContextFocusCutSyntaxProofV1 (focusCutCases)
open Paper16AccessibilityMilestoneWrappedJoinedContextMappedCutTargetsV2
open Paper16AccessibilityMilestoneWrappedJoinedContextMappedPartProofV1
  (contextMoveGraph2 contextBinaryTape exact_OpenMappedContextPart)
open Paper16AccessibilityMilestoneWrappedJoinedStatMappedBagsTargetsV1 (StatMappedPermutations)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem retainGraph2 {β : Type} (P : Program 2) (v a b : OTerm α)
    (j : α → β) (Δ : List (Formula β)) (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ)
    (held : D B Γ (programGraph P (suc v) ![a,b])) :
    D B Δ (programGraph P (suc (v.relabel j)) ![a.relabel j,b.relabel j]) := by
  simpa only [sucRelabel] using contextMoveGraph2 P (suc v) a b j Δ keep held

private theorem pairAtKept (L : Program 3) (types : List Nat)
    (ctx a b src dst rawKept peeledLeft peeledRight before after mappedSource mappedTarget kept : OTerm α)
    (goal : Formula α)
    (leftCell : D B Γ (consGraph peeledLeft a rawKept))
    (rightCell : D B Γ (consGraph peeledRight b rawKept))
    (leftPerm : D B Γ (programGraph permutation (suc z) ![src,peeledLeft]))
    (rightPerm : D B Γ (programGraph permutation (suc z) ![dst,peeledRight]))
    (leftAddress : D B Γ (programGraph (childAddress L types) (suc before) ![ctx,a]))
    (rightAddress : D B Γ (programGraph (childAddress L types) (suc after) ![ctx,b]))
    (leftMap : D B Γ (programGraph (addressSlots L types) mappedSource ![src,ctx]))
    (rightMap : D B Γ (programGraph (addressSlots L types) mappedTarget ![dst,ctx]))
    (keptMap : D B Γ (programGraph (addressSlots L types) kept ![rawKept,ctx]))
    (use : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (removed added l r : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      StatMappedPermutations B Δ (mappedSource.relabel j) (mappedTarget.relabel j) (kept.relabel j)
        removed added l r →
      D B Δ (consGraph removed (suc (before.relabel j)) z) →
      D B Δ (consGraph added (suc (after.relabel j)) z) → D B Δ (goal.relabel j)) : D B Γ goal := by
  apply exact_OpenMappedContextPart L types B α Γ ctx a src rawKept peeledLeft before mappedSource kept goal
    leftCell leftPerm leftAddress leftMap keptMap
  intro β j Δ removed l keep rem lAppend lObserve
  have cell := renameInto rightCell j Δ keep
  rw [consGraphRename] at cell
  have perm := retainGraph2 permutation z dst peeledRight j Δ keep rightPerm
  simp only [zRelabel] at perm
  apply exact_OpenMappedContextPart L types B β Δ (ctx.relabel j) (b.relabel j) (dst.relabel j)
    (rawKept.relabel j) (peeledRight.relabel j) (after.relabel j) (mappedTarget.relabel j)
    (kept.relabel j) (goal.relabel j) cell perm
    (retainGraph2 (childAddress L types) after ctx b j Δ keep rightAddress)
    (contextMoveGraph2 (addressSlots L types) mappedTarget dst ctx j Δ keep rightMap)
    (contextMoveGraph2 (addressSlots L types) kept rawKept ctx j Δ keep keptMap)
  intro γ k Ω added r stay add rAppend rObserve
  have first := retainGraph2 permutation z (mappedSource.relabel j) l k Ω stay lObserve
  have joined := renameInto lAppend k Ω stay
  have singleton := renameInto rem k Ω stay
  simp only [appendRename,Term.relabel_relabel] at joined
  simp only [consGraphRename,sucRelabel,zRelabel,Term.relabel_relabel] at singleton
  simp only [zRelabel,Term.relabel_relabel] at first
  rw [formulaRelabelComposition]
  exact use γ (k ∘ j) Ω (removed.relabel k) added (l.relabel k) r (keepThrough j k keep stay)
    ⟨first,by simpa only [Term.relabel_relabel] using rObserve,joined,
     by simpa only [Term.relabel_relabel] using rAppend⟩
    singleton (by simpa only [Term.relabel_relabel] using add)

theorem exact_OpenMappedContextCut : OpenMappedContextCut := by
  intro L types B α Γ ctx a b src dst before after leftOut rightOut goal cut
    leftAddr rightAddr leftRead rightRead use
  apply focusCutCases a b src dst goal cut
  intro β j Δ rawKept lp rp keep held
  apply binaryCases (addressSlots L types) rawKept (ctx.relabel j) (goal.relabel j)
  intro γ k Ω kept stay keptGraph
  let n := k ∘ j
  have all := keepThrough j k keep stay
  obtain ⟨partition⟩ := held
  have firstCell := renameInto (show D B Δ (consGraph lp (a.relabel j) rawKept) from
    ⟨Derivation.conjunctionLeft partition⟩) k Ω stay
  have lastCell := renameInto (show D B Δ (consGraph rp (b.relabel j) rawKept) from
    ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight partition)⟩) k Ω stay
  have firstPerm := retainGraph2 permutation z (src.relabel j) lp k Ω stay
    ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight (Derivation.conjunctionRight partition))⟩
  have lastPerm := retainGraph2 permutation z (dst.relabel j) rp k Ω stay
    ⟨Derivation.conjunctionRight (Derivation.conjunctionRight (Derivation.conjunctionRight partition))⟩
  have rest : D B Ω (programGraph (addressSlots L types) kept ![rawKept.relabel k,ctx.relabel n]) := by
    simpa only [graph2,contextBinaryTape,n,Term.relabel_relabel] using keptGraph
  simp only [consGraphRename,Term.relabel_relabel] at firstCell lastCell
  simp only [zRelabel,Term.relabel_relabel] at firstPerm lastPerm
  rw [formulaRelabelComposition]
  apply pairAtKept L types (ctx.relabel n) (a.relabel n) (b.relabel n) (src.relabel n) (dst.relabel n)
    (rawKept.relabel k) (lp.relabel k) (rp.relabel k) (before.relabel n) (after.relabel n)
    (leftOut.relabel n) (rightOut.relabel n) kept (goal.relabel n)
    firstCell lastCell firstPerm lastPerm
    (retainGraph2 (childAddress L types) before ctx a n Ω all leftAddr)
    (retainGraph2 (childAddress L types) after ctx b n Ω all rightAddr)
    (contextMoveGraph2 (addressSlots L types) leftOut src ctx n Ω all leftRead)
    (contextMoveGraph2 (addressSlots L types) rightOut dst ctx n Ω all rightRead) rest
  intro δ m Ξ removed added l r retain facts rem add
  rw [formulaRelabelComposition]
  exact use δ (m ∘ n) Ξ ((rawKept.relabel k).relabel m) (kept.relabel m) removed added l r
    (keepThrough n m all retain)
    (by simpa only [Term.relabel_relabel] using
      contextMoveGraph2 (addressSlots L types) kept (rawKept.relabel k) (ctx.relabel n) m Ξ retain rest)
    (by simpa only [Term.relabel_relabel] using facts)
    (by simpa only [Term.relabel_relabel] using rem)
    (by simpa only [Term.relabel_relabel] using add)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextMappedCutProofV1

#print axioms LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextMappedCutProofV1.exact_OpenMappedContextCut
