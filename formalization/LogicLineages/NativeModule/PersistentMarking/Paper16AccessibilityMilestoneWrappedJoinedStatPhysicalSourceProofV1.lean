module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatPhysicalSourceTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBagsOpenProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatFrontMasksProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatMarkMaskProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatShapeProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.GuardedSourceSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

/-! Frozen da851e55. Exact physical source decoder, shared by the original
canonical-root assembly and the physical matrix-image route. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatPhysicalSourceProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqnRelabel sucRelabel zRelabel)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename packedBodyRename)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput markInput)
open Paper16AccessibilityMilestoneWrappedJoinedStatBagsOpenProofV1 (exact_OpenPhysicalStatBagsAt)
open Paper16AccessibilityMilestoneWrappedJoinedStatFrontMasksProofV1 (exact_OpenStatFrontMasks)
open Paper16AccessibilityMilestoneWrappedJoinedStatMarkMaskProofV1 (exact_OpenPhysicalStatMarkScan)
open Paper16AccessibilityMilestoneWrappedJoinedStatPhysicalSourceTargetsV1
open Paper16AccessibilityMilestoneWrappedJoinedStatShapeProofV1 (exact_OpenPhysicalStatShape)
open Paper16AccessibilityMilestoneWrappedJoinedStatShapeTargetsV1 (PhysicalStatShape)

attribute [local irreducible] programGraph

theorem moveStatShape {B : Positive (Fin 1)} {α β : Type} {Γ : List (Formula α)} {Δ : List (Formula β)}
    (q payload r f ann label bs es g ts part kept removed added : OTerm α)
    (j : α → β) (keep : ∀ p ∈ Γ, p.relabel j ∈ Δ)
    (old : PhysicalStatShape B Γ q payload r f ann label bs es g ts part kept removed added) :
    PhysicalStatShape B Δ (q.relabel j) (payload.relabel j) (r.relabel j)
      (f.relabel j) (ann.relabel j) (label.relabel j) (bs.relabel j) (es.relabel j)
      (g.relabel j) (ts.relabel j) (part.relabel j) (kept.relabel j) (removed.relabel j) (added.relabel j) := by
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [eqnRelabel,labelOutput,rawConsRename,packedBodyRename,numeralRename,sucRelabel,
      List.map_cons,List.map_nil] using renameInto old.numbered j Δ keep
  · simpa only [eqnRelabel,markInput,rawConsRename,packedBodyRename,numeralRename,zRelabel,
      List.map_cons,List.map_nil] using renameInto old.ordinary j Δ keep
  · simpa only [eqnRelabel,rawConsRename,packedBodyRename,numeralRename,List.map_cons,List.map_nil]
      using renameInto old.wrapper j Δ keep
  · simpa only [eqnRelabel,rawConsRename,packedBodyRename,numeralRename,List.map_cons,List.map_nil]
      using renameInto old.fields j Δ keep

theorem exact_OpenStatPhysicalSource : OpenStatPhysicalSource := by
  intro S K Decl origin leaf installed B α Γ q payload r goal guard held use
  obtain ⟨shapeMask,bagMask,markMask,rankMask⟩ := exact_OpenStatFrontMasks S K Decl origin leaf installed B α Γ q payload r held
  apply exact_OpenPhysicalStatShape B α Γ q payload r goal guard shapeMask
  intro β j Δ f ann label bs es g ts part kept removed added keep shape
  have bag := renameInto bagMask j Δ keep
  simp only [programRename,tripleInputsRename,sucRelabel,zRelabel] at bag
  apply exact_OpenPhysicalStatBagsAt B β Δ (q.relabel j) (payload.relabel j) (r.relabel j) f ann label bs es
    g ts part kept removed added (goal.relabel j) shape.numbered shape.ordinary shape.wrapper shape.fields bag
  intro γ k Ω src dst ks rs ads left right stay reads parts
  let ren := k ∘ j
  have scope : ∀ p ∈ Γ, p.relabel ren ∈ Ω := by
    intro p old
    simpa only [ren,formulaRelabelComposition] using stay _ (keep p old)
  have physical := moveStatShape _ _ _ _ _ _ _ _ _ _ _ _ _ _ k stay shape
  have mark := renameInto markMask ren Ω scope
  have rank := renameInto rankMask ren Ω scope
  simp only [programRename,tripleInputsRename,sucRelabel,zRelabel] at mark rank
  have scan := exact_OpenPhysicalStatMarkScan Decl B γ Ω (q.relabel ren) (payload.relabel ren) (r.relabel ren)
    (part.relabel k) (kept.relabel k) (removed.relabel k) (added.relabel k) (bs.relabel k) (ts.relabel k)
    src dst ks rs ads left right
    (by simpa only [ren,Term.relabel_relabel] using physical.wrapper) physical.fields reads mark
  have done := use γ ren Ω (f.relabel k) (ann.relabel k) (label.relabel k) (bs.relabel k) (es.relabel k)
    (g.relabel k) (ts.relabel k) (part.relabel k) (kept.relabel k) (removed.relabel k) (added.relabel k)
    src dst ks rs ads left right scope (by simpa only [ren,Term.relabel_relabel] using physical) reads parts scan rank
  simpa only [ren,formulaRelabelComposition] using done

#print axioms exact_OpenStatPhysicalSource

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatPhysicalSourceProofV1
