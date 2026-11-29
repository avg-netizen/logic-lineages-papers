module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesScratchOriginTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesSlotOriginProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesSortOriginProofV3
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof

/-! Original source seed of an accepted member of a checked constructor bag. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesScratchOriginProofV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceBranchProof (successorBranchElim zeroBranchElim)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalAcceptanceSupportProof (programCompositionCases)
open ID1Completion.InternalControlGraphSupportProof (valueUnique headTransport)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalRawListRecursionProof (nilRecover)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open ID1Completion.InternalTagArithmeticSupportProof (sucNeZeroApply)
open ID1Completion.SourceComputabilityCompletion.OriginalNumericListSort (sort)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalDirectBoundaryGuardsTargets (typedScratch)
open NumberedWindowInternalDirectTypedListTargets (parsedPayload)
open NumberedWindowInternalFreshProbeParsedEmitter (rawContext)
open NumberedWindowInternalFreshProbeProof (optionGraphCases)
open NumberedWindowInternalSparsePathEnvelope (applyUnary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (inputsRename unaryRename moveReport)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseScratchMembership
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof (graphRename)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1
open Paper16AccessibilityMilestoneConstructorCoordinatesScratchOriginTargetsV1
open Paper16AccessibilityMilestoneConstructorCoordinatesSlotOriginTargetsV1
open Paper16AccessibilityMilestoneConstructorCoordinatesSlotOriginProofV1 (exact_ConstructorSlotOrigin)
open Paper16AccessibilityMilestoneConstructorCoordinatesSortOriginProofV3 (exact_SortedScratchMemberOrigin)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (hyp andI andL andR mp)

attribute [local irreducible] programGraph

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem candidateOfMember (i p : Program 1) (x scratch a : OTerm α)
    (held : Nonempty (Derivation B Γ (unary (checkedScratch i p) scratch x)))
    (hit : Nonempty (Derivation B Γ (memberGraph scratch a))) :
    Nonempty (Derivation B Γ (unary p scratch x)) := by
  let check := applyUnary (typedScratch i) p
  apply optionGraphCases check ![x] (unary p scratch x)
  · intro β j Δ keep failed
    rw [inputsRename] at failed
    rw [unaryRename]
    let q := x.relabel j
    let b := scratch.relabel j
    let k := a.relabel j
    have actual := moveReport j Δ keep (checkedScratch i p) scratch x held
    have zero := zeroBranchElim check (constantZero 1) p b ![q] failed actual
    have e := valueUnique (constantZero 1) b z ![q] zero (constantZeroValue ![q])
    have member := renameInto hit j Δ keep
    rw [graphRename] at member
    have impossible : Nonempty (Derivation B Δ (memberGraph z k)) :=
      headTransport scratchMember (suc z) b z ![k] e member
    have rejects := nilRecover memberBase memberStep (suc z) ![k] impossible
    obtain ⟨bad⟩ := valueUnique memberBase (suc z) z ![k] rejects (constantZeroValue ![k])
    exact ⟨Derivation.explosion (sucNeZeroApply bad)⟩
  · intro β j Δ n keep success
    rw [inputsRename] at success
    rw [unaryRename]
    have actual := moveReport j Δ keep (checkedScratch i p) scratch x held
    exact successorBranchElim check (constantZero 1) p (scratch.relabel j) n ![x.relabel j] success actual

theorem exact_ConstructorScratchSlotOrigin : ConstructorScratchSlotOrigin := by
  intro i L types extras B α Γ x scratch a goal held hit use
  let slots := if extras then extraSlots else baseSlots
  let parsed := applyUnary parsedPayload slots
  let fs : Fin 2 → Program 1 := ![parsed,rawContext]
  let map : Program 1 := .composition (addressSlots L types) fs
  let candidate := candidateScratch L types slots
  have carrier := candidateOfMember i candidate x scratch a held hit
  apply programCompositionCases sort (fun _ : Fin 1 => map) scratch ![x] goal carrier
  intro β j ys Δ keep sorted produced
  let out := ys 0
  have tape : ys = ![out] := by
    funext k
    obtain rfl := Fin.eq_zero k
    rfl
  rw [tape] at sorted
  have read : Nonempty (Derivation B Δ (unary map out (x.relabel j))) := by
    have read := produced 0
    change Nonempty (Derivation B Δ (programGraph map out
      (fun k : Fin 1 => ((![x] : Fin 1 → OTerm α) k).relabel j))) at read
    rw [inputsRename] at read
    exact read
  have found := renameInto hit j Δ keep
  rw [graphRename] at found
  have unsorted := exact_SortedScratchMemberOrigin B β Δ out (a.relabel j) (scratch.relabel j) sorted found
  apply programCompositionCases (addressSlots L types) fs out ![x.relabel j] (goal.relabel j) read
  intro γ k fields Ω stay mapped inputs
  let m := k ∘ j
  let seeds := fields 0
  let ctx := fields 1
  have fieldsEq : fields = ![seeds,ctx] := by
    funext n
    exact Fin.cases rfl (Fin.cases rfl (fun u => Fin.elim0 u)) n
  rw [fieldsEq] at mapped
  have parsedActual : Nonempty (Derivation B Ω (unary parsed seeds (x.relabel m))) := by
    have h := inputs 0
    change Nonempty (Derivation B Ω (programGraph parsed seeds
      (fun n : Fin 1 => ((![x.relabel j] : Fin 1 → OTerm β) n).relabel k))) at h
    rw [inputsRename] at h
    simpa only [unary,m,Term.relabel_relabel] using h
  have contextActual : Nonempty (Derivation B Ω (unary rawContext ctx (x.relabel m))) := by
    have h := inputs 1
    change Nonempty (Derivation B Ω (programGraph rawContext ctx
      (fun n : Fin 1 => ((![x.relabel j] : Fin 1 → OTerm β) n).relabel k))) at h
    rw [inputsRename] at h
    simpa only [unary,m,Term.relabel_relabel] using h
  have mappedMember : Nonempty (Derivation B Ω (memberGraph (out.relabel k) (a.relabel m))) := by
    have h := renameInto unsorted k Ω stay
    rw [graphRename] at h
    simpa only [m,Term.relabel_relabel] using h
  have memberOrigin := mp (exact_ConstructorSlotOrigin L types B γ Ω seeds ctx (a.relabel m) (out.relabel k))
    (andI mapped mappedMember)
  obtain ⟨originProof⟩ := memberOrigin
  let l : γ → γ ⊕ Fin 1 := Sum.inl
  let seed : OTerm (γ ⊕ Fin 1) := .var (.inr 0)
  let H := originBody L types seeds ctx (a.relabel m)
  let Θ := H :: Ω.map weaken
  let r := l ∘ m
  have retainΩ (f : Formula γ) (hf : f ∈ Ω) : f.relabel l ∈ Θ :=
    List.mem_cons_of_mem H (List.mem_map.mpr ⟨f,hf,rfl⟩)
  have retainΓ (f : Formula α) (hf : f ∈ Γ) : f.relabel r ∈ Θ := by
    have middle : f.relabel m ∈ Ω := by
      simpa only [m,formulaRelabelComposition] using stay (f.relabel j) (keep f hf)
    simpa only [r,formulaRelabelComposition] using retainΩ (f.relabel m) middle
  have witnessed : Nonempty (Derivation B Θ
      (originFields L types (seeds.relabel l) (ctx.relabel l) ((a.relabel m).relabel l) seed)) := hyp
  have c := moveReport l Θ retainΩ rawContext ctx (x.relabel m) contextActual
  have p := moveReport l Θ retainΩ parsed seeds (x.relabel m) parsedActual
  have finish : Nonempty (Derivation B Θ (goal.relabel r)) :=
    use _ r Θ (ctx.relabel l) (seeds.relabel l) seed retainΓ
      (by simpa only [r,Term.relabel_relabel] using c)
      (by simpa only [r,Term.relabel_relabel] using p)
      (andL witnessed)
      (by simpa only [r,Term.relabel_relabel] using andR witnessed)
  have result : Nonempty (Derivation B Θ (weaken ((goal.relabel j).relabel k))) := by
    simpa only [weaken,r,m,formulaRelabelComposition] using finish
  obtain ⟨done⟩ := result
  exact ⟨Derivation.existentialElimination originProof done⟩

#print axioms exact_ConstructorScratchSlotOrigin

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesScratchOriginProofV2
