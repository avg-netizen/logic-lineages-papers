module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFoldBagsTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalDirectBoundaryGuardsTargets
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFoldBagsProofV1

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
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.SourceComputabilityCompletion.OriginalNumericListSort (sort)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalDirectBoundaryGuardsTargets (typedScratch)
open NumberedWindowInternalDirectTypedListTargets (parsedPayload)
open NumberedWindowInternalFreshProbeParsedEmitter (rawContext)
open NumberedWindowInternalFreshProbeProof (optionGraphCases)
open NumberedWindowInternalFunctionalRawRepack (repack)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePathEnvelope (applyUnary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (inputsRename makeUnary moveReport)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1
  (addressSlots candidateScratch checkedScratch scratchBag coordinateBag)
open Paper16AccessibilityMilestoneWrappedJoinedFoldBagsTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem keepComp {β γ : Type} {Δ : List (Formula β)} {Θ : List (Formula γ)}
    {j : α → β} {k : β → γ} (keep : ∀ p ∈ Γ, p.relabel j ∈ Δ)
    (stay : ∀ p ∈ Δ, p.relabel k ∈ Θ) : ∀ p ∈ Γ, p.relabel (k ∘ j) ∈ Θ := by
  intro p hp
  simpa only [formulaRelabelComposition] using stay _ (keep p hp)

private theorem buildAddressFold (G : Program 3) (types : List Nat) (read : Program 1)
    (x ctx list out : OTerm α)
    (selected : D B Γ (unary (applyUnary parsedPayload read) list x))
    (context : D B Γ (unary rawContext ctx x))
    (mapped : D B Γ (programGraph (addressSlots G types) out ![list,ctx])) :
    D B Γ (unary (.composition (addressSlots G types) ![applyUnary parsedPayload read,rawContext]) out x) := by
  apply compositionValue (addressSlots G types) ![applyUnary parsedPayload read,rawContext]
    out ![x] ![list,ctx] mapped
  exact fun j => Fin.cases selected (Fin.cases context (fun i => Fin.elim0 i)) j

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

set_option maxHeartbeats 800000 in
theorem exact_SharedConstructorBagsFromAddressFold : SharedConstructorBagsFromAddressFold := by
  intro i G types extras B α Γ x y ctx slotsX slotsY listX listY goal read
    contextX contextY slotX slotY parseX parseY compare use
  let fold := addressSlots G types
  let choose := applyUnary parsedPayload read
  let foldAt : Program 1 := .composition fold ![choose,rawContext]
  let candidate := candidateScratch G types read
  let scratchCode := scratchBag i G types extras
  have inputsX := makeUnary parsedPayload read listX x slotsX parseX slotX
  have inputsY := makeUnary parsedPayload read listY y slotsY parseY slotY
  apply programCases fold ![listX,ctx] goal
  intro β j Δ l keep left
  rw [binaryInputsRename] at left
  apply programCases fold ![listY.relabel j,ctx.relabel j] (goal.relabel j)
  intro γ k Θ r stay right
  rw [binaryInputsRename] at right
  let ren := k ∘ j
  let all := keepComp keep stay
  let a := x.relabel ren
  let b := y.relabel ren
  let c := ctx.relabel ren
  let value := l.relabel k
  have old := renameInto left k Θ stay
  simp only [programRename,binaryInputsRename,Term.relabel_relabel] at old right
  have equal := compare γ ren Θ value r all old right
  have mappedX := buildAddressFold G types read a c (listX.relabel ren) value
    (moveReport ren Θ all choose listX x inputsX) (moveReport ren Θ all rawContext ctx x contextX) old
  have mappedY := buildAddressFold G types read b c (listY.relabel ren) value
    (moveReport ren Θ all choose listY y inputsY) (moveReport ren Θ all rawContext ctx y contextY)
    (outputTransport fold r value ![listY.relabel ren,c] (equal.map symm) right)
  apply programCases sort ![value] ((goal.relabel j).relabel k)
  intro δ m Ξ sorted retain sortedRun
  rw [inputsRename] at sortedRun
  have cx : D B Ξ (unary candidate sorted (a.relabel m)) :=
    makeUnary sort foldAt sorted (a.relabel m) (value.relabel m) sortedRun
      (moveReport m Ξ retain foldAt value a mappedX)
  have cy : D B Ξ (unary candidate sorted (b.relabel m)) :=
    makeUnary sort foldAt sorted (b.relabel m) (value.relabel m) sortedRun
      (moveReport m Ξ retain foldAt value b mappedY)
  apply sameChecked i candidate (a.relabel m) (b.relabel m) sorted (((goal.relabel j).relabel k).relabel m) cx cy
  intro ε n Ω scratch holds hx hy
  apply programCases repack ![scratch] _
  intro ζ p Φ packed lasts packedRun
  rw [inputsRename] at packedRun
  have sx : D B Φ (unary scratchCode (scratch.relabel p) (((a.relabel m).relabel n).relabel p)) :=
    moveReport p Φ lasts scratchCode scratch _ hx
  have sy : D B Φ (unary scratchCode (scratch.relabel p) (((b.relabel m).relabel n).relabel p)) :=
    moveReport p Φ lasts scratchCode scratch _ hy
  have xAt := makeUnary repack scratchCode packed _ (scratch.relabel p) packedRun sx
  have yAt := makeUnary repack scratchCode packed _ (scratch.relabel p) packedRun sy
  let ren' := p ∘ (n ∘ (m ∘ ren))
  have final := use ζ ren' Φ (scratch.relabel p) packed (keepComp (keepComp (keepComp all retain) holds) lasts)
    (by simpa only [ren',a,scratchCode,Term.relabel_relabel,Function.comp_assoc] using sx)
    (by simpa only [ren',b,scratchCode,Term.relabel_relabel,Function.comp_assoc] using sy)
    (by simpa only [ren',a,coordinateBag,scratchCode,Term.relabel_relabel,Function.comp_assoc] using xAt)
    (by simpa only [ren',b,coordinateBag,scratchCode,Term.relabel_relabel,Function.comp_assoc] using yAt)
  simpa only [ren',ren,formulaRelabelComposition] using final

#print axioms exact_SharedConstructorBagsFromAddressFold

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFoldBagsProofV1
