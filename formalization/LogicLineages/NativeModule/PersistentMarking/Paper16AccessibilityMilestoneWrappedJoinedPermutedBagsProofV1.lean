module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedPermutedBagsTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalDirectBoundaryGuardsTargets
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalFiniteBlocksSubstitutionProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.GuardedSourceSyntaxProof

import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedAddressPermutationProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSortPermutationProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof

/-! Frozen targets SHA-256 `819edf58f6ea11773f479b2686ab9feb7a7050e5e202520413ed5b92bf400322`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedPermutedBagsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchIntro successorBranchIntro)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalControlGraphSupportProof (compositionValue programRename outputTransport)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open ID1Completion.InternalTagArithmeticSyntaxProof (sucRelabel zRelabel)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalFiniteBlocksSubstitutionProof (renameIdentity)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open ID1Completion.SourceComputabilityCompletion.OriginalNumericListSort (sort)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalDirectBoundaryGuardsTargets (typedScratch)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalDirectTypedListTargets (parsedPayload)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeParsedEmitter (rawContext)
open NumberedWindowInternalFreshProbeProof (optionGraphCases)
open NumberedWindowInternalFunctionalRawRepack (repack)
open NumberedWindowInternalLiteralEnrichedEdgeProof (D)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePathEnvelope (applyUnary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (inputsRename makeUnary moveReport)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1
  (addressSlots candidateScratch checkedScratch scratchBag coordinateBag)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (headCode rankQuery rankDispatch)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open Paper16AccessibilityMilestoneWrappedJoinedAddressPermutationTargetsV1 (addressPermutationReports)
open Paper16AccessibilityMilestoneWrappedJoinedAddressPermutationProofV1 (exact_AddressSlotsRespectsPermutation)
open Paper16AccessibilityMilestoneWrappedJoinedSortPermutationTargetsV1 (sortedPermutationReports)
open Paper16AccessibilityMilestoneWrappedJoinedSortPermutationProofV1 (exact_SortRespectsScratchPermutation)
open Paper16AccessibilityMilestoneWrappedJoinedPermutedBagsTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem keepComp {β γ : Type} {Δ : List (Formula β)} {Θ : List (Formula γ)}
    {j : α → β} {k : β → γ} (keep : ∀ p ∈ Γ, p.relabel j ∈ Δ)
    (stay : ∀ p ∈ Δ, p.relabel k ∈ Θ) : ∀ p ∈ Γ, p.relabel (k ∘ j) ∈ Θ := by
  intro p hp
  simpa only [formulaRelabelComposition] using stay _ (keep p hp)

private theorem unaryCases (p : Program 1) (x : OTerm α) (goal : Formula α)
    (use : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (v : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) → D B Δ (unary p v (x.relabel j)) → D B Δ (goal.relabel j)) :
    D B Γ goal := by
  apply programCases p ![x] goal
  intro β j Δ v keep held
  rw [inputsRename] at held
  exact use β j Δ v keep held

private theorem binaryCases (p : Program 2) (x y : OTerm α) (goal : Formula α)
    (use : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (v : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (programGraph p v ![x.relabel j,y.relabel j]) → D B Δ (goal.relabel j)) :
    D B Γ goal := by
  apply programCases p ![x,y] goal
  intro β j Δ v keep held
  rw [binaryInputsRename] at held
  exact use β j Δ v keep held

private theorem selectedAddresses (G : Program 3) (types : List Nat) (read : Program 1)
    (x ctx list out : OTerm α)
    (selected : D B Γ (unary (applyUnary parsedPayload read) list x))
    (context : D B Γ (unary rawContext ctx x))
    (mapped : D B Γ (programGraph (addressSlots G types) out ![list,ctx])) :
    D B Γ (unary (.composition (addressSlots G types) ![applyUnary parsedPayload read,rawContext]) out x) := by
  apply compositionValue (addressSlots G types) ![applyUnary parsedPayload read,rawContext]
    out ![x] ![list,ctx] mapped
  exact fun j => Fin.cases selected (Fin.cases context (fun i => Fin.elim0 i)) j

private theorem movePerm {β : Type} (left right : OTerm α) (j : α → β) (Δ : List (Formula β))
    (keep : ∀ p ∈ Γ, p.relabel j ∈ Δ) (h : D B Γ (programGraph permutation (suc z) ![left,right])) :
    D B Δ (programGraph permutation (suc z) ![left.relabel j,right.relabel j]) := by
  simpa only [programRename,binaryInputsRename,sucRelabel,zRelabel] using renameInto h j Δ keep

private theorem sameSort (x y out : OTerm α)
    (count : D B Γ (programGraph permutation (suc z) ![x,y]))
    (ran : D B Γ (unary sort out x)) : D B Γ (unary sort out y) := by
  apply unaryCases sort y _
  intro β j Δ returned keep got
  rw [unaryRename]
  have compare := movePerm x y j Δ keep count
  have original := moveReport j Δ keep sort out x ran
  obtain ⟨counts⟩ := compare
  obtain ⟨left⟩ := original
  obtain ⟨right⟩ := got
  have e := exact_SortRespectsScratchPermutation B β Δ (x.relabel j) (y.relabel j) (out.relabel j) returned
    ⟨.conjunctionIntroduction counts (.conjunctionIntroduction left right)⟩
  exact outputTransport sort returned (out.relabel j) ![y.relabel j] (e.map symm) ⟨right⟩

set_option maxHeartbeats 720000 in
private theorem permutedCandidates (G : Program 3) (types : List Nat) (read : Program 1)
    (x y ctx slotsX slotsY listX listY : OTerm α) (goal : Formula α)
    (contextX : D B Γ (unary rawContext ctx x)) (contextY : D B Γ (unary rawContext ctx y))
    (slotX : D B Γ (unary read slotsX x)) (slotY : D B Γ (unary read slotsY y))
    (parseX : D B Γ (unary parsedPayload listX slotsX))
    (parseY : D B Γ (unary parsedPayload listY slotsY))
    (count : D B Γ (programGraph permutation (suc z) ![listX,listY]))
    (use : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (out : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      D B Δ (unary (candidateScratch G types read) out (x.relabel j)) →
      D B Δ (unary (candidateScratch G types read) out (y.relabel j)) →
      D B Δ (goal.relabel j)) : D B Γ goal := by
  let M := addressSlots G types
  let P := applyUnary parsedPayload read
  let child : Program 1 := .composition M ![P,rawContext]
  have orderedX := makeUnary parsedPayload read listX x slotsX parseX slotX
  have orderedY := makeUnary parsedPayload read listY y slotsY parseY slotY
  apply binaryCases M listX ctx goal
  intro β j Δ mX keep mapX
  apply binaryCases M (listY.relabel j) (ctx.relabel j) (goal.relabel j)
  intro γ k Θ mY stay mapY
  let ren := k ∘ j
  have all := keepComp keep stay
  have prior := renameInto mapX k Θ stay
  simp only [programRename,binaryInputsRename,Term.relabel_relabel] at prior
  let A := listX.relabel ren
  let R := listY.relabel ren
  let c := ctx.relabel ren
  let a := x.relabel ren
  let b := y.relabel ren
  let l := mX.relabel k
  have atX : D B Θ (programGraph M l ![A,c]) := prior
  have atY : D B Θ (programGraph M mY ![R,c]) := by
    simpa only [R,c,ren,Term.relabel_relabel] using mapY
  have together := movePerm listX listY ren Θ all count
  obtain ⟨countHere⟩ := together
  obtain ⟨leftHere⟩ := atX
  obtain ⟨rightHere⟩ := atY
  have mappedPermutation := exact_AddressSlotsRespectsPermutation G types B γ Θ A R c l mY
    ⟨.conjunctionIntroduction countHere (.conjunctionIntroduction leftHere rightHere)⟩
  have readX := selectedAddresses G types read a c A l
    (moveReport ren Θ all P listX x orderedX) (moveReport ren Θ all rawContext ctx x contextX)
    ⟨leftHere⟩
  have readY := selectedAddresses G types read b c R mY
    (moveReport ren Θ all P listY y orderedY) (moveReport ren Θ all rawContext ctx y contextY)
    ⟨rightHere⟩
  apply unaryCases sort l ((goal.relabel j).relabel k)
  intro δ h Ω sorted retain sortedLeft
  have sortedRight := sameSort (l.relabel h) (mY.relabel h) sorted
    (movePerm l mY h Ω retain mappedPermutation) sortedLeft
  have newX := makeUnary sort child sorted (a.relabel h) (l.relabel h) sortedLeft
    (moveReport h Ω retain child l a readX)
  have newY := makeUnary sort child sorted (b.relabel h) (mY.relabel h) sortedRight
    (moveReport h Ω retain child mY b readY)
  have done := use δ (h ∘ ren) Ω sorted (keepComp all retain)
    (by simpa only [child,M,P,a,Term.relabel_relabel,candidateScratch] using newX)
    (by simpa only [child,M,P,b,Term.relabel_relabel,candidateScratch] using newY)
  simpa only [ren,formulaRelabelComposition] using done

private theorem sameChecked (i candidate : Program 1) (x y v : OTerm α) (goal : Formula α)
    (candidateX : D B Γ (unary candidate v x)) (candidateY : D B Γ (unary candidate v y))
    (use : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (scratch : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (unary (checkedScratch i candidate) scratch (x.relabel j)) →
      D B Δ (unary (checkedScratch i candidate) scratch (y.relabel j)) →
      D B Δ (goal.relabel j)) : D B Γ goal := by
  let typed := typedScratch i
  let test := applyUnary typed candidate
  apply optionGraphCases typed ![v] goal
  · intro β j Δ keep rejected
    rw [inputsRename] at rejected
    have runX := makeUnary typed candidate z (x.relabel j) (v.relabel j) rejected
      (moveReport j Δ keep candidate v x candidateX)
    have runY := makeUnary typed candidate z (y.relabel j) (v.relabel j) rejected
      (moveReport j Δ keep candidate v y candidateY)
    exact use β j Δ z keep
      (zeroBranchIntro test (constantZero 1) candidate z ![x.relabel j] runX (constantZeroValue ![x.relabel j]))
      (zeroBranchIntro test (constantZero 1) candidate z ![y.relabel j] runY (constantZeroValue ![y.relabel j]))
  · intro β j Δ a keep accepted
    rw [inputsRename] at accepted
    have cx := moveReport j Δ keep candidate v x candidateX
    have cy := moveReport j Δ keep candidate v y candidateY
    have runX := makeUnary typed candidate (suc a) (x.relabel j) (v.relabel j) accepted cx
    have runY := makeUnary typed candidate (suc a) (y.relabel j) (v.relabel j) accepted cy
    exact use β j Δ (v.relabel j) keep
      (successorBranchIntro test (constantZero 1) candidate (v.relabel j) a ![x.relabel j] runX cx)
      (successorBranchIntro test (constantZero 1) candidate (v.relabel j) a ![y.relabel j] runY cy)

theorem exact_SharedConstructorBagsFromSlotPermutation : SharedConstructorBagsFromSlotPermutation := by
  intro i G types extras B α Γ x y ctx slotsX slotsY listX listY goal read
    contextX contextY left right parsedX parsedY perm use
  let candidate := candidateScratch G types read
  let scratchCode := scratchBag i G types extras
  apply permutedCandidates G types read x y ctx slotsX slotsY listX listY goal
    contextX contextY left right parsedX parsedY perm
  intro β j Δ v keep cx cy
  apply sameChecked i candidate (x.relabel j) (y.relabel j) v (goal.relabel j) cx cy
  intro γ k Θ scratch stay hx hy
  apply unaryCases repack scratch ((goal.relabel j).relabel k)
  intro δ l Ω result retain packed
  have readX := moveReport l Ω retain scratchCode scratch _ hx
  have readY := moveReport l Ω retain scratchCode scratch _ hy
  have xAt := makeUnary repack scratchCode result (((x.relabel j).relabel k).relabel l) (scratch.relabel l) packed readX
  have yAt := makeUnary repack scratchCode result (((y.relabel j).relabel k).relabel l) (scratch.relabel l) packed readY
  have final := use δ (l ∘ (k ∘ j)) Ω (scratch.relabel l) result (keepComp (keepComp keep stay) retain)
    (by simpa only [Term.relabel_relabel] using readX)
    (by simpa only [Term.relabel_relabel] using readY)
    (by simpa only [coordinateBag, scratchCode, Term.relabel_relabel] using xAt)
    (by simpa only [coordinateBag, scratchCode, Term.relabel_relabel] using yAt)
  simpa only [formulaRelabelComposition] using final

#print axioms exact_SharedConstructorBagsFromSlotPermutation

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedPermutedBagsProofV1
