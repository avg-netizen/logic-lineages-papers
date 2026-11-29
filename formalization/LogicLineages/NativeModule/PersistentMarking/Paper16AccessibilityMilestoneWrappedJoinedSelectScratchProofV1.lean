module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectScratchTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesSlotOriginProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesSortOriginProofV3
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectMemberProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectPositiveProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalDirectTypedScratchAllMembersProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof

/-! Frozen target SHA-256 a2fe31957587145e3cbabbd151214ce05cebd280529f8609996bb39fe9489bcb. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectScratchProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceBranchProof (successorBranchIntro)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalControlGraphSupportProof (compositionValue programRename zeroSuccessorCases)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open ID1Completion.SourceComputabilityCompletion.OriginalNumericListSort (sort)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalDirectBoundaryGuardsTargets (typedScratch)
open NumberedWindowInternalDirectTypedListTargets (parsedPayload)
open NumberedWindowInternalDirectTypedScratchAllMembersTargets (allMembers)
open NumberedWindowInternalDirectTypedScratchAllMembersProof (exact_TypedScratchAllMembers)
open NumberedWindowInternalFreshProbeParsedEmitter (rawContext)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePathEnvelope (applyUnary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (inputsRename unaryRename makeUnary moveReport)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseScratchMembership (scratchMember)
open NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof (graphRename)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1
  (childAddress addressSlots candidateScratch checkedScratch scratchBag)
open Paper16AccessibilityMilestoneConstructorCoordinatesSlotOriginProofV1 (exact_ConstructorSlotOrigin)
open Paper16AccessibilityMilestoneConstructorCoordinatesSlotOriginTargetsV1 (originBody originFields)
open Paper16AccessibilityMilestoneConstructorCoordinatesSortOriginProofV3 (exact_SortedScratchMemberOrigin)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andI andR hyp wk impI mp)
open Paper16AccessibilityMilestoneWrappedJoinedSelectMemberProofV1
  (exact_OpenAddressSlotsKeepsMember exact_OpenSortKeepsMember)
open Paper16AccessibilityMilestoneWrappedJoinedSelectPositiveProofV1 (exact_OpenAddressSlotsExcludesZero)
open Paper16AccessibilityMilestoneWrappedJoinedSelectScratchTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem keepComp {β γ : Type} {Δ : List (Formula β)} {Θ : List (Formula γ)}
    {j : α → β} {k : β → γ} (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ)
    (stay : ∀ f ∈ Δ, f.relabel k ∈ Θ) : ∀ f ∈ Γ, f.relabel (k ∘ j) ∈ Θ := by
  intro f hf
  simpa only [formulaRelabelComposition] using stay (f.relabel j) (keep f hf)

private theorem moveScalars {β : Type} (j : α → β) (Δ : List (Formula β))
    (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ) {i : Program 1} {G : Program 3} {types : List Nat} {ctx : OTerm α}
    (scalar : PositiveSlotScalars B Γ i G types ctx) :
    PositiveSlotScalars B Δ i G types (ctx.relabel j) := by
  intro γ k Θ seed n stay active
  exact scalar γ (k ∘ j) Θ seed n (keepComp keep stay) (by simpa only [Term.relabel_relabel] using active)

private theorem moveMap (G : Program 3) (types : List Nat) (raw ctx out : OTerm α)
    {β : Type} (j : α → β) (Δ : List (Formula β)) (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ)
    (run : D B Γ (programGraph (addressSlots G types) out ![raw,ctx])) :
    D B Δ (programGraph (addressSlots G types) (out.relabel j) ![raw.relabel j,ctx.relabel j]) := by
  simpa only [programRename,binaryInputsRename] using renameInto run j Δ keep

private theorem positiveMemberScalar (i : Program 1) (G : Program 3) (types : List Nat)
    (ctx raw out k : OTerm α) (scalar : PositiveSlotScalars B Γ i G types ctx)
    (mapped : D B Γ (programGraph (addressSlots G types) out ![raw,ctx]))
    (hit : D B Γ (memberGraph out (suc k))) : D B Γ (unary i (suc z) (suc k)) := by
  obtain ⟨found⟩ := mp (exact_ConstructorSlotOrigin G types B α Γ raw ctx (suc k) out) (andI mapped hit)
  let j : α → α ⊕ Fin 1 := Sum.inl
  let seed : OTerm (α ⊕ Fin 1) := .var (.inr 0)
  let H := originBody G types raw ctx (suc k)
  let Δ := H :: Γ.map weaken
  have keep (f : Formula α) (held : f ∈ Γ) : f.relabel j ∈ Δ :=
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f,held,rfl⟩)
  have actual : D B Δ (originFields G types (raw.relabel j) (ctx.relabel j) (suc (k.relabel j)) seed) := by
    have unpacked : D B Δ H := hyp
    simpa only [H,originBody,j,sucRelabel,seed] using unpacked
  have done := scalar _ j Δ seed (k.relabel j) keep (andR actual)
  have yielded : D B Δ (weaken (unary i (suc z) (suc k))) := by
    change D B Δ ((unary i (suc z) (suc k)).relabel j)
    simp only [unaryRename,sucRelabel,zRelabel]
    exact done
  exact ⟨Derivation.existentialElimination found (Classical.choice yielded)⟩

private theorem mappedMemberScalar (i : Program 1) (G : Program 3) (types : List Nat)
    (ctx raw out key : OTerm α) (scalar : PositiveSlotScalars B Γ i G types ctx)
    (mapped : D B Γ (programGraph (addressSlots G types) out ![raw,ctx]))
    (hit : D B Γ (memberGraph out key)) : D B Γ (unary i (suc z) key) := by
  apply zeroSuccessorCases Γ key (unary i (suc z) key)
  · let Δ := eqn key z :: Γ
    have occurrence : D B Δ (memberGraph out z) :=
      inputsTransport scratchMember (suc z) ![out,key] ![out,z]
        (fun slot => Fin.cases ⟨refl out⟩ (Fin.cases hyp (fun j => Fin.elim0 j)) slot) (wk hit)
    have impossible := mp (wk (exact_OpenAddressSlotsExcludesZero G types B α Γ raw ctx out mapped)) occurrence
    exact impossible.map Derivation.explosion
  · intro β j Δ k keep same
    let a := key.relabel j
    let o := out.relabel j
    have old := renameInto hit j Δ keep
    rw [graphRename] at old
    have occurrence : D B Δ (memberGraph o (suc k)) :=
      inputsTransport scratchMember (suc z) ![o,a] ![o,suc k]
        (fun slot => Fin.cases ⟨refl o⟩ (Fin.cases same (fun t => Fin.elim0 t)) slot) old
    have delivered := positiveMemberScalar i G types (ctx.relabel j) (raw.relabel j) o k
      (moveScalars j Δ keep scalar) (moveMap G types raw ctx out j Δ keep mapped) occurrence
    simp only [unaryRename,sucRelabel,zRelabel]
    exact inputsTransport i (suc z) ![suc k] ![a]
      (fun slot => by obtain rfl := Fin.eq_zero slot; exact same.map ID1Completion.InternalTagArithmeticSupportProof.symm)
      delivered

theorem exact_OpenTypedMappedScratch : OpenTypedMappedScratch := by
  intro i G types B α Γ ctx raw mapped bag scalar actualMap sorted
  let j : α → α ⊕ Fin 1 := Sum.inl
  let key : OTerm (α ⊕ Fin 1) := .var (.inr 0)
  let H := memberGraph (bag.relabel j) key
  let Δ := H :: Γ.map weaken
  have keep (f : Formula α) (held : f ∈ Γ) : f.relabel j ∈ Δ :=
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f,held,rfl⟩)
  have fromMap := exact_SortedScratchMemberOrigin B _ Δ (mapped.relabel j) key (bag.relabel j)
    (moveReport j Δ keep sort bag mapped sorted) hyp
  have each := mappedMemberScalar i G types (ctx.relabel j) (raw.relabel j) (mapped.relabel j) key
    (moveScalars j Δ keep scalar) (moveMap G types raw ctx mapped j Δ keep actualMap) fromMap
  have all : D B Γ (allMembers i bag) :=
    ⟨Derivation.universalIntroduction (Classical.choice (impI each))⟩
  exact mp (andR (exact_TypedScratchAllMembers i B α Γ bag)) all

theorem exact_OpenSelectCandidateScratchMember : OpenSelectCandidateScratchMember := by
  intro i G types extras B α Γ x ctx slot raw seed value goal reader scalar context read parsed member selected use
  let F := addressSlots G types
  apply programCases F ![raw,ctx] goal
  intro β j Δ mapped keep mappedGraph
  rw [binaryInputsRename] at mappedGraph
  apply programCases sort ![mapped] (goal.relabel j)
  intro γ k Θ bag stay sorted
  rw [inputsRename] at sorted
  let ren := k ∘ j
  let x' := x.relabel ren
  let c := ctx.relabel ren
  let raw' := raw.relabel ren
  let a := seed.relabel ren
  let n := value.relabel ren
  let mid := mapped.relabel k
  have retain := keepComp keep stay
  have mapRun : D B Θ (programGraph F mid ![raw',c]) := by
    simpa only [raw',c,ren,Term.relabel_relabel] using moveMap G types (raw.relabel j) (ctx.relabel j) mapped k Θ stay mappedGraph
  have chosen := renameInto selected ren Θ retain
  simp only [programRename,binaryInputsRename,sucRelabel] at chosen
  have occurrence := renameInto member ren Θ retain
  rw [graphRename] at occurrence
  have inMap := exact_OpenAddressSlotsKeepsMember G types B γ Θ raw' c a n mid occurrence chosen mapRun
  have inBag := exact_OpenSortKeepsMember B γ Θ mid (suc n) bag sorted inMap
  have checked := exact_OpenTypedMappedScratch i G types B γ Θ c raw' mid bag
    (moveScalars ren Θ retain scalar) mapRun sorted
  let parsedReader := applyUnary parsedPayload reader
  let mapFn : Program 1 := .composition F ![parsedReader,rawContext]
  let cand := candidateScratch G types reader
  have inList := makeUnary parsedPayload reader raw' x' (slot.relabel ren)
    (moveReport ren Θ retain parsedPayload raw slot parsed) (moveReport ren Θ retain reader slot x read)
  have candidates : D B Θ (unary mapFn mid x') := by
    apply compositionValue F ![parsedReader,rawContext] mid ![x'] ![raw',c] mapRun
    exact fun i => Fin.cases inList
      (Fin.cases (moveReport ren Θ retain rawContext ctx x context) (fun t => Fin.elim0 t)) i
  have candidateValue : D B Θ (unary cand bag x') := makeUnary sort mapFn bag x' mid sorted candidates
  have accepted := makeUnary (typedScratch i) cand (suc z) x' bag checked candidateValue
  have retainsBag : D B Θ (unary (scratchBag i G types extras) bag x') :=
    successorBranchIntro (applyUnary (typedScratch i) cand) (constantZero 1) cand bag z ![x']
      accepted candidateValue
  rw [formulaRelabelComposition]
  exact use γ ren Θ bag retain retainsBag inBag

#print axioms exact_OpenTypedMappedScratch
#print axioms exact_OpenSelectCandidateScratchMember

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectScratchProofV1
