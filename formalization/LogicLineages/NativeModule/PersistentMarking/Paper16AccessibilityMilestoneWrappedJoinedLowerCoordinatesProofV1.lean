module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedLowerTargetsV2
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

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedLowerCoordinatesProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchIntro successorBranchIntro)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalControlGraphSupportProof (compositionValue)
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
open Paper16AccessibilityMilestoneWrappedJoinedLowerTargetsV2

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

private theorem sameCandidate (G : Program 3) (types : List Nat) (read : Program 1)
    (x y ctx slots : OTerm α) (goal : Formula α)
    (contextX : D B Γ (unary rawContext ctx x)) (contextY : D B Γ (unary rawContext ctx y))
    (slotsX : D B Γ (unary read slots x)) (slotsY : D B Γ (unary read slots y))
    (use : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (v : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (unary (candidateScratch G types read) v (x.relabel j)) →
      D B Δ (unary (candidateScratch G types read) v (y.relabel j)) →
      D B Δ (goal.relabel j)) : D B Γ goal := by
  apply unaryCases parsedPayload slots goal
  intro β j Δ list keep parsed
  have listX := makeUnary parsedPayload read list (x.relabel j) (slots.relabel j) parsed
    (moveReport j Δ keep read slots x slotsX)
  have listY := makeUnary parsedPayload read list (y.relabel j) (slots.relabel j) parsed
    (moveReport j Δ keep read slots y slotsY)
  apply binaryCases (addressSlots G types) list (ctx.relabel j) (goal.relabel j)
  intro γ k Θ out stay mapped
  let child : Program 1 := .composition (addressSlots G types) ![applyUnary parsedPayload read,rawContext]
  have movedX := moveReport (k ∘ j) Θ (keepComp keep stay) rawContext ctx x contextX
  have movedY := moveReport (k ∘ j) Θ (keepComp keep stay) rawContext ctx y contextY
  have contextX' : D B Θ (unary rawContext ((ctx.relabel j).relabel k) ((x.relabel j).relabel k)) := by
    simpa only [Term.relabel_relabel] using movedX
  have contextY' : D B Θ (unary rawContext ((ctx.relabel j).relabel k) ((y.relabel j).relabel k)) := by
    simpa only [Term.relabel_relabel] using movedY
  have childrenX : D B Θ (unary child out ((x.relabel j).relabel k)) :=
    selectedAddresses G types read _ _ _ out (moveReport k Θ stay _ list _ listX) contextX' mapped
  have childrenY : D B Θ (unary child out ((y.relabel j).relabel k)) :=
    selectedAddresses G types read _ _ _ out (moveReport k Θ stay _ list _ listY) contextY' mapped
  apply unaryCases sort out ((goal.relabel j).relabel k)
  intro δ l Ω sorted retain sortedRun
  have newX := makeUnary sort child sorted (((x.relabel j).relabel k).relabel l) (out.relabel l)
    sortedRun (moveReport l Ω retain child out _ childrenX)
  have newY := makeUnary sort child sorted (((y.relabel j).relabel k).relabel l) (out.relabel l)
    sortedRun (moveReport l Ω retain child out _ childrenY)
  have final := use δ (l ∘ (k ∘ j)) Ω sorted (keepComp (keepComp keep stay) retain)
    (by simpa only [Term.relabel_relabel,child,candidateScratch] using newX)
    (by simpa only [Term.relabel_relabel,child,candidateScratch] using newY)
  simpa only [formulaRelabelComposition] using final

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

theorem exact_SharedConstructorBagReports : SharedConstructorBagReports := by
  intro i G types extras B α Γ x y ctx slots goal read contextX contextY slotsX slotsY use
  let candidate := candidateScratch G types read
  let scratchCode := scratchBag i G types extras
  apply sameCandidate G types read x y ctx slots goal contextX contextY slotsX slotsY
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

private theorem queryAtHead (code : Nat) (x f bit : OTerm α)
    (head : D B Γ (unary headCode f x))
    (cmp : D B Γ (programGraph equalityTest bit ![f,numeral code])) :
    D B Γ (unary (rankQuery code) bit x) := by
  apply compositionValue equalityTest ![headCode,literal 1 code] bit ![x] ![f,numeral code] cmp
  exact fun j => Fin.cases head (Fin.cases (literalGraph code ![x]) (fun i => Fin.elim0 i)) j

theorem exact_SharedConstructorRankReports : SharedConstructorRankReports := by
  intro rows B α Γ x y f goal headX headY use
  induction rows generalizing α with
  | nil =>
    have done := use α id Γ (numeral 0)
      (by intro p hp; simpa only [renameIdentity] using hp)
      (by simpa only [rankDispatch, unary, Term.relabel_id] using (literalGraph (body := B) (Γ := Γ) 0 ![x]))
      (by simpa only [rankDispatch, unary, Term.relabel_id] using (literalGraph (body := B) (Γ := Γ) 0 ![y]))
    simpa only [renameIdentity] using done
  | cons entry more ih =>
    obtain ⟨code,rank⟩ := entry
    apply optionGraphCases equalityTest ![f,numeral code] goal
    · intro β j Δ keep rejected
      rw [binaryInputsRename,numeralRename] at rejected
      have headX' := moveReport j Δ keep headCode f x headX
      have headY' := moveReport j Δ keep headCode f y headY
      have noX := queryAtHead code (x.relabel j) (f.relabel j) z headX' rejected
      have noY := queryAtHead code (y.relabel j) (f.relabel j) z headY' rejected
      apply ih β Δ (x.relabel j) (y.relabel j) (f.relabel j) (goal.relabel j) headX' headY'
      intro γ k Θ r stay rankX rankY
      have testedX := moveReport k Θ stay (rankQuery code) z (x.relabel j) noX
      have testedY := moveReport k Θ stay (rankQuery code) z (y.relabel j) noY
      simp only [ID1Completion.InternalTagArithmeticSyntaxProof.zRelabel] at testedX testedY
      have xrank := zeroBranchIntro (rankQuery code) (rankDispatch more) (literal 1 rank) r
        ![(x.relabel j).relabel k] testedX rankX
      have yrank := zeroBranchIntro (rankQuery code) (rankDispatch more) (literal 1 rank) r
        ![(y.relabel j).relabel k] testedY rankY
      have done := use γ (k ∘ j) Θ r (keepComp keep stay)
        (by simpa only [rankDispatch,unary,Term.relabel_relabel] using xrank)
        (by simpa only [rankDispatch,unary,Term.relabel_relabel] using yrank)
      simpa only [formulaRelabelComposition] using done
    · intro β j Δ a keep accepted
      rw [binaryInputsRename,numeralRename] at accepted
      have hx := queryAtHead code (x.relabel j) (f.relabel j) (suc a)
        (moveReport j Δ keep headCode f x headX) accepted
      have hy := queryAtHead code (y.relabel j) (f.relabel j) (suc a)
        (moveReport j Δ keep headCode f y headY) accepted
      exact use β j Δ (numeral rank) keep
        (successorBranchIntro (rankQuery code) (rankDispatch more) (literal 1 rank)
          (numeral rank) a ![x.relabel j] hx (literalGraph rank ![x.relabel j]))
        (successorBranchIntro (rankQuery code) (rankDispatch more) (literal 1 rank)
          (numeral rank) a ![y.relabel j] hy (literalGraph rank ![y.relabel j]))

#print axioms exact_SharedConstructorBagReports
#print axioms exact_SharedConstructorRankReports

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedLowerCoordinatesProofV1
