module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextMovingTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatCoordinatesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatReportScopeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectScratchProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatCountdownSyntaxProofV3
import LogicLineages.PersistentMarking.NumberedWindowInternalDirectSourcePartitionRawGraphProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextMovingProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open ID1Completion.SourceComputabilityCompletion.OriginalNumericListSort (sort)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalDirectSourcePartitionRawGraphProof (keepThrough)
open NumberedWindowInternalDirectTypedListTargets (parsedPayload)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalFunctionalRawRepack (repack)
open NumberedWindowInternalFunctionalRawRepackProof (repackGraph)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename tripleInputsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (addressSlots)
open Paper16AccessibilityMilestoneWrappedJoinedContextMovingTargetsV1
open Paper16AccessibilityMilestoneWrappedJoinedSelectScratchProofV1 (exact_OpenTypedMappedScratch)
open Paper16AccessibilityMilestoneWrappedJoinedSelectScratchTargetsV1 (PositiveSlotScalars)
open Paper16AccessibilityMilestoneWrappedJoinedStatCoordinatesProofV1 (exact_OpenStatCanonicalCoordinate)
open Paper16AccessibilityMilestoneWrappedJoinedStatCountdownSyntaxProofV3 (addressRename)
open Paper16AccessibilityMilestoneWrappedJoinedStatReportScopeProofV1
  (exact_OpenStatContextReports exact_OpenStatUnaryReports)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem unaryTape (x : OTerm α) : (Fin.cons x Fin.elim0 : Fin 1 → OTerm α) = ![x] := by
  funext i
  obtain rfl := Fin.eq_zero i
  rfl

private theorem moveScalars {β : Type} (j : α → β) (Δ : List (Formula β))
    (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ)
    {i : Program 1} {G : Program 3} {types : List Nat} {ctx : OTerm α}
    (scalar : PositiveSlotScalars B Γ i G types ctx) :
    PositiveSlotScalars B Δ i G types (ctx.relabel j) := by
  intro γ k Ω seed n stay active
  exact scalar γ (k ∘ j) Ω seed n (keepThrough j k keep stay)
    (by simpa only [Term.relabel_relabel] using active)

private theorem moveHeader {β : Type} (seed : OTerm α) (j : α → β) (Δ : List (Formula β))
    (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ)
    (held : D B Γ (unary (header 4 2) (suc z) seed) ∨ D B Γ (unary (header 5 5) (suc z) seed)) :
    D B Δ (unary (header 4 2) (suc z) (seed.relabel j)) ∨
      D B Δ (unary (header 5 5) (suc z) (seed.relabel j)) := by
  rcases held with ordinary | numbered
  · exact Or.inl (by simpa only [unaryRename,sucRelabel,zRelabel] using renameInto ordinary j Δ keep)
  · exact Or.inr (by simpa only [unaryRename,sucRelabel,zRelabel] using renameInto numbered j Δ keep)

theorem exact_OpenContextMovingCoordinates : OpenContextMovingCoordinates := by
  intro i Q L types extra G reader stable B α Γ ctx ty seeds selected slots parsed goal
    scalars headers least slotRead sourceParsed use
  apply exact_OpenStatContextReports 2 (addressSlots G types) B α Γ ctx parsed goal
  intro β j Δ mapped keep mappedRun
  apply exact_OpenStatUnaryReports 2 sort B β Δ mapped (goal.relabel j)
  intro γ k Ω ordered stay orderRun
  apply exact_OpenStatUnaryReports 2 repack B γ Ω ordered ((goal.relabel j).relabel k)
  intro δ m Ξ coordinate onward repackRun
  let tail := m ∘ k
  let n := tail ∘ j
  have all := keepThrough j tail keep (keepThrough k m stay onward)
  let atCtx := ctx.relabel n
  let atTy := ty.relabel n
  let maps : Fin 2 → OTerm δ := fun q => (mapped q).relabel tail
  let sorted : Fin 2 → OTerm δ := fun q => (ordered q).relabel m
  let G' := addressSlots G types
  have mapRead (q : Fin 2) : D B Ξ (programGraph G' (maps q) ![(parsed q).relabel n,atCtx]) := by
    simpa only [G',maps,atCtx,n,programRename,binaryInputsRename,Term.relabel_relabel] using
      renameInto (mappedRun q) tail Ξ (keepThrough k m stay onward)
  have sortRead (q : Fin 2) : D B Ξ (unary sort (sorted q) (maps q)) := by
    simpa only [sorted,maps,tail,unaryRename,Term.relabel_relabel] using renameInto (orderRun q) m Ξ onward
  have packRead (q : Fin 2) : D B Ξ (repackGraph (coordinate q) (sorted q)) := by
    simpa only [repackGraph,unary,unaryTape,sorted] using repackRun q
  have positive := moveScalars n Ξ all scalars
  have actual : ContextMovingReports i G types extra B Ξ atCtx atTy
      (fun q => (selected q).relabel n) (fun q => (parsed q).relabel n) maps sorted coordinate := by
    refine ⟨mapRead,sortRead,packRead,?_,?_⟩
    · intro q
      exact exact_OpenTypedMappedScratch i G types B δ Ξ atCtx ((parsed q).relabel n) (maps q) (sorted q)
        positive (mapRead q) (sortRead q)
    · intro q
      have selectedRun := renameInto (least q) n Ξ all
      simp only [programRename,tripleInputsRename,sucRelabel] at selectedRun
      have originalSlot := renameInto (slotRead q) n Ξ all
      simp only [unaryRename,addressRename] at originalSlot
      have read := renameInto (sourceParsed q) n Ξ all
      simp only [unaryRename] at read
      exact (exact_OpenStatCanonicalCoordinate i Q L types extra stable B δ Ξ atCtx atTy
        ((seeds q).relabel n) ((selected q).relabel n) ((slots q).relabel n) ((parsed q).relabel n)
        (maps q) (sorted q) (coordinate q) positive (moveHeader (seeds q) n Ξ all (headers q))
        selectedRun originalSlot read (mapRead q) (sortRead q) (repackRun q)).2
  have done := use δ n Ξ maps sorted coordinate all actual
  simpa only [n,tail,formulaRelabelComposition,Function.comp_assoc] using done

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextMovingProofV1

#print axioms LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextMovingProofV1.exact_OpenContextMovingCoordinates
