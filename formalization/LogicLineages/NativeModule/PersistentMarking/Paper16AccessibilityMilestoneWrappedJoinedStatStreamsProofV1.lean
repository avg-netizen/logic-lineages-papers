module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatStreamsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatReportScopeProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

/-! Frozen 8374dd03. Choose the actual original maps and each following
tape under one composed continuation, retaining every graph report. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatStreamsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalApplicationCertificateConstructors (graph2)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.SourceComputabilityCompletion.OriginalNumericListSort (sort)
open NumberedWindowInternalFunctionalRawRepack (repack)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (addressSlots)
open Paper16AccessibilityMilestoneWrappedJoinedStatReportScopeProofV1
  (exact_OpenStatContextReports exact_OpenStatUnaryReports)
open Paper16AccessibilityMilestoneWrappedJoinedStatStreamsTargetsV1

attribute [local irreducible] programGraph

private theorem keepTwo {α β γ : Type} {Γ : List (Formula α)} {Δ : List (Formula β)} {Ω : List (Formula γ)}
    {j : α → β} {k : β → γ} (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ)
    (stay : ∀ f ∈ Δ, f.relabel k ∈ Ω) : ∀ f ∈ Γ, f.relabel (k ∘ j) ∈ Ω := by
  intro f h
  simpa only [formulaRelabelComposition] using stay _ (keep f h)

private theorem finTwo {α : Type} (a b : OTerm α) :
    (Fin.cons a (Fin.cons b Fin.elim0) : Fin 2 → OTerm α) = ![a,b] := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)) i

set_option maxHeartbeats 650000 in
theorem exact_OpenStatStreams : OpenStatStreams := by
  intro L types B α Γ ctx src dst ks rs ads left right goal use
  let raw : Fin 7 → OTerm α := ![src,dst,ks,rs,ads,left,right]
  apply exact_OpenStatContextReports 7 (addressSlots L types) B α Γ ctx raw goal
  intro β j Δ mapped keep slotRun
  apply exact_OpenStatUnaryReports 2 sort B β Δ ![mapped 0,mapped 1] (goal.relabel j)
  intro γ k Ω sorted stay sortRun
  let packInputs : Fin 4 → OTerm γ :=
    ![sorted 0,sorted 1,(mapped 2).relabel k,(mapped 3).relabel k]
  apply exact_OpenStatUnaryReports 4 repack B γ Ω packInputs ((goal.relabel j).relabel k)
  intro δ m Ξ packed carry packedRun
  let onward := m ∘ k
  let ren := onward ∘ j
  let keys : Fin 7 → OTerm δ := fun i => (mapped i).relabel onward
  let ordered : Fin 2 → OTerm δ := fun i => (sorted i).relabel m
  have getSlot (i : Fin 7) : D B Ξ (graph2 (addressSlots L types) (keys i) ((raw i).relabel ren) (ctx.relabel ren)) := by
    simpa only [graph2,finTwo,programRename,binaryInputsRename,keys,ren,Term.relabel_relabel] using
      renameInto (slotRun i) onward Ξ (keepTwo stay carry)
  have baseA : D B Ω (unary sort (sorted 0) ((mapped 0).relabel k)) := sortRun 0
  have baseB : D B Ω (unary sort (sorted 1) ((mapped 1).relabel k)) := sortRun 1
  have keptRaw : D B Ξ (unary repack (packed 2) (((mapped 2).relabel k).relabel m)) := packedRun 2
  have removedRaw : D B Ξ (unary repack (packed 3) (((mapped 3).relabel k).relabel m)) := packedRun 3
  have sortedA : D B Ξ (unary sort (ordered 0) (keys 0)) := by
    simpa only [unaryRename,ordered,keys,onward,Term.relabel_relabel] using renameInto baseA m Ξ carry
  have sortedB : D B Ξ (unary sort (ordered 1) (keys 1)) := by
    simpa only [unaryRename,ordered,keys,onward,Term.relabel_relabel] using renameInto baseB m Ξ carry
  have actual : StatStreams L types B Ξ (ctx.relabel ren) (src.relabel ren) (dst.relabel ren)
      (ks.relabel ren) (rs.relabel ren) (ads.relabel ren) (left.relabel ren) (right.relabel ren) keys ordered packed := by
    refine ⟨⟨getSlot 0,getSlot 1,getSlot 2,getSlot 3,getSlot 4,getSlot 5,getSlot 6⟩,
      sortedA,sortedB,?_,?_,?_,?_⟩
    · exact packedRun 0
    · exact packedRun 1
    · simpa only [keys,onward,Term.relabel_relabel] using keptRaw
    · simpa only [keys,onward,Term.relabel_relabel] using removedRaw
  have done := use δ ren Ξ keys ordered packed (keepTwo keep (keepTwo stay carry)) actual
  simpa only [ren,onward,formulaRelabelComposition,Function.comp_assoc] using done

#print axioms exact_OpenStatStreams

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatStreamsProofV1
