module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFAbsStreamsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFAbsMapSingletonProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatAddressAppendProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatReportScopeProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalScratchAppendOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof

/-! Frozen target SHA-256 2476a51454f23afd798f18956f729e7dbd6ad4690459d0824fc855e81157ecc1. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFAbsStreamsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalApplicationCertificateConstructors (graph2)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalListCodecSupportProof (consGraphRename)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (zRelabel)
open ID1Completion.SourceComputabilityCompletion.OriginalNumericListSort (sort)
open NumberedWindowInternalFunctionalRawRepack (repack)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalScratchAppendOpenSyntaxProof (appendRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (addressSlots)
open Paper16AccessibilityMilestoneWrappedJoinedFAbsMapSingletonProofV1 (exact_OpenFAbsMapSingleton)
open Paper16AccessibilityMilestoneWrappedJoinedFAbsStreamsTargetsV1
open Paper16AccessibilityMilestoneWrappedJoinedStatAddressAppendProofV1 (exact_AddressSlotsCommuteAppend)
open Paper16AccessibilityMilestoneWrappedJoinedStatReportScopeProofV1
  (exact_OpenStatContextReports exact_OpenStatUnaryReports)

attribute [local irreducible] programGraph

private theorem scopeComp {α β γ : Type} {Γ : List (Formula α)} {Δ : List (Formula β)}
    {Ω : List (Formula γ)} {j : α → β} {k : β → γ}
    (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ) (stay : ∀ f ∈ Δ, f.relabel k ∈ Ω) :
    ∀ f ∈ Γ, f.relabel (k ∘ j) ∈ Ω := by
  intro f h
  simpa only [formulaRelabelComposition] using stay _ (keep f h)

private theorem finTwo {α : Type} (a b : OTerm α) :
    (Fin.cons a (Fin.cons b Fin.elim0) : Fin 2 → OTerm α) = ![a,b] := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)) i

set_option maxHeartbeats 650000 in
theorem exact_OpenFAbsSlotStreams : OpenFAbsSlotStreams := by
  intro G types B α Γ ctx ty arg least base old inserted joined goal fresh raw single append child use
  apply exact_OpenFAbsMapSingleton G types B α Γ ctx ty arg least inserted goal single child
  intro β j Δ freshMap keep oneMap oneCell
  apply exact_OpenStatContextReports 3 (addressSlots G types) B β Δ (ctx.relabel j)
    (fun i => (raw i).relabel j) (goal.relabel j)
  intro γ k Ω mapped stay maps
  apply exact_OpenStatUnaryReports 3 sort B γ Ω mapped ((goal.relabel j).relabel k)
  intro δ m Ξ sorted carry sorts
  apply exact_OpenStatUnaryReports 3 repack B δ Ξ sorted (((goal.relabel j).relabel k).relabel m)
  intro ε n Λ packed move repacks
  let later := n ∘ m
  let tail := later ∘ k
  let ren := tail ∘ j
  let all := scopeComp keep (scopeComp stay (scopeComp carry move))
  let images : Fin 3 → OTerm ε := fun i => (mapped i).relabel later
  let ordered : Fin 3 → OTerm ε := fun i => (sorted i).relabel n
  let singleton := freshMap.relabel tail
  let c := ctx.relabel ren
  have getMap (i : Fin 3) : D B Λ (programGraph (addressSlots G types) (images i) ![(raw i).relabel ren,c]) := by
    simpa only [images,c,programRename,binaryInputsRename,ren,tail,Term.relabel_relabel,Function.comp_assoc] using
      renameInto (maps i) later Λ (scopeComp carry move)
  have getSort (i : Fin 3) : D B Λ (unary sort (ordered i) (images i)) := by
    simpa only [ordered,images,later,unaryRename,Term.relabel_relabel] using renameInto (sorts i) n Λ move
  have extraMap := renameInto oneMap tail Λ (scopeComp stay (scopeComp carry move))
  simp only [programRename,binaryInputsRename,Term.relabel_relabel] at extraMap
  have freshCell := renameInto oneCell tail Λ (scopeComp stay (scopeComp carry move))
  simp only [consGraphRename,zRelabel,Term.relabel_relabel] at freshCell
  have rawAppend := renameInto append ren Λ all
  rw [appendRename] at rawAppend
  have oldInput : raw 1 = old := rfl
  have joinedInput : raw 2 = joined := rfl
  have mappedAppend := exact_AddressSlotsCommuteAppend G types B ε Λ (old.relabel ren) (inserted.relabel ren)
    c (joined.relabel ren) (images 1) singleton (images 2) rawAppend
    (by simpa only [graph2,finTwo,oldInput] using getMap 1)
    (by simpa only [graph2,finTwo,singleton,c,ren] using extraMap)
    (by simpa only [graph2,finTwo,joinedInput] using getMap 2)
  have full : FAbsSlotStreams G types B Λ c (fresh.relabel ren) (fun i => (raw i).relabel ren)
      images ordered packed singleton :=
    ⟨getMap,getSort,repacks,(by simpa only [ren,singleton] using freshCell),mappedAppend⟩
  have done := use ε ren Λ images ordered packed singleton all full
  simpa only [ren,tail,later,formulaRelabelComposition,Function.comp_assoc] using done

#print axioms exact_OpenFAbsSlotStreams

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFAbsStreamsProofV1
