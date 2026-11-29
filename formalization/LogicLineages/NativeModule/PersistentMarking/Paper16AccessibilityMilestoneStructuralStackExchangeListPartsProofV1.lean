module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeListPartsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangePairReportsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeBooleanProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangePropositionalProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeKeyChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypedMemoChildClosedProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseOrderedMinimumOpenStepProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphStepSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenCellProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalPairingOrderArithmeticProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

/-! The two exact list alternatives use the actual earlier original term/list columns.
Frozen target SHA-256 `fb1adba95692ceca6c2c8b6ef91daa96793e8c01ad74398dd010616ff9876d16`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeListPartsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (constantZero conjunction)
open ID1Completion.InternalAcceptanceBranchProof (successorBranchIntro successorBranchElim)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionAccept conjunctionRecover)
open ID1Completion.InternalAcceptanceSupportProof (programCases compositionRecover)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalEqualityTestProof (equalityOfAcceptance)
open ID1Completion.InternalEqualityTestCompositionProof (equalityOfEqual)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalOriginalPairingOrderArithmeticProof (strictTransport)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalAuxExchangeMemoStepTargets (unaryAfter binaryAfter rawSource rawTarget)
open NumberedWindowInternalAuxExchangeMemoOpenStepCodeProof (unaryGraph binaryGraph keyReports)
open NumberedWindowInternalAuxExchangeKeyChecks (exact_OpenRawConsBounds exact_OpenSparsePairStrict)
open NumberedWindowInternalLiteralTypedMemoChildClosedProof (typedPairRename)
open NumberedWindowInternalSparseFieldCell (cellGood cellHead cellTail)
open NumberedWindowInternalSparseFieldParser (scratchTable)
open NumberedWindowInternalSparseOrderedMinimumOpenStepProof (disjRename)
open ID1Completion.InternalRecursionGraphStepSyntaxProof (conjunctionRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename tripleInputsRename)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeMemoTargetsV2
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoProofV1 (exact_OpenExchangeRankColumnLookup)
open Paper16AccessibilityMilestoneStructuralStackExchangePairReportsTargetsV2
open Paper16AccessibilityMilestoneStructuralStackExchangePairReportsProofV1
  (exact_ExchangePredecessorReport exact_OpenExchangeStageProjection)
open Paper16AccessibilityMilestoneStructuralStackExchangeBooleanProofV1 (exact_OpenExchangeConjunctiveEither)
open Paper16AccessibilityMilestoneStructuralStackExchangePropositionalProofV1 (exact_ExchangeDisjunctionMap)
open Paper16AccessibilityMilestoneStructuralStackExchangeListPartsTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

theorem exchangeSelectorEquality (p q : Program 4) (xs : Fin 4 → OTerm α) (a b : OTerm α)
    (left : G B Γ p a xs) (right : G B Γ q b xs) :
    G B Γ (binaryAfter equalityTest p q) (suc z) xs ↔ D B Γ (eqn a b) := by
  exact ⟨fun h => equalityOfAcceptance a b
    (compositionRecover equalityTest ![p,q] (suc z) xs ![a,b] h
      (fun i => Fin.cases left (Fin.cases right (fun k => Fin.elim0 k)) i)),
    fun h => binaryGraph equalityTest p q (suc z) a b xs (equalityOfEqual a b h) left right⟩

theorem exchangeMapDisjunction {p q r s : Formula α}
    (first : ∀ (Δ : List (Formula α)), (∀ f ∈ Γ, f ∈ Δ) → (D B Δ p ↔ D B Δ r))
    (second : ∀ (Δ : List (Formula α)), (∀ f ∈ Γ, f ∈ Δ) → (D B Δ q ↔ D B Δ s)) :
    D B Γ (p ⊔ q) ↔ D B Γ (r ⊔ s) := by
  constructor
  · exact exact_ExchangeDisjunctionMap B α Γ p q r s
      ((first _ (fun f h => List.mem_cons_of_mem _ h)).mp ⟨.hypothesis List.mem_cons_self⟩)
      ((second _ (fun f h => List.mem_cons_of_mem _ h)).mp ⟨.hypothesis List.mem_cons_self⟩)
  · exact exact_ExchangeDisjunctionMap B α Γ r s p q
      ((first _ (fun f h => List.mem_cons_of_mem _ h)).mpr ⟨.hypothesis List.mem_cons_self⟩)
      ((second _ (fun f h => List.mem_cons_of_mem _ h)).mpr ⟨.hypothesis List.mem_cons_self⟩)

theorem exchangeMapConjunction (p q : Program 4) (xs : Fin 4 → OTerm α) (r s : Formula α)
    (h : G B Γ p (suc z) xs ↔ D B Γ r) (k : G B Γ q (suc z) xs ↔ D B Γ s) :
    G B Γ (conjunction p q) (suc z) xs ↔ D B Γ (r ⊓ s) := by
  constructor
  · intro held
    obtain ⟨both⟩ := conjunctionRecover p q xs held
    obtain ⟨first⟩ := h.mp ⟨.conjunctionLeft both⟩
    obtain ⟨second⟩ := k.mp ⟨.conjunctionRight both⟩
    exact ⟨.conjunctionIntroduction first second⟩
  · rintro ⟨both⟩
    exact conjunctionAccept p q xs (h.mpr ⟨.conjunctionLeft both⟩) (k.mpr ⟨.conjunctionRight both⟩)

private theorem atPair (H : Program 2) (Dec : Program 1) (Bag : Program 2)
    (a b t u prior old : OTerm α)
    (key : D B Γ (eqn (suc prior) (pairTerm (rawCons a t) (rawCons b u))))
    (table : G B Γ (scratchTable (constantOne 2) (exchangeStage H Dec Bag)) old ![prior,z,z]) :
    G B Γ (exchangeProjection false H Dec Bag) (suc z) ![rawCons a t,rawCons b u] ↔
      D B Γ (exchangeListAlternatives H Dec Bag a b t u) := by
  let A := rawCons a t
  let B' := rawCons b u
  let xs : Fin 4 → OTerm α := ![prior,old,z,z]
  let h := unaryAfter cellHead rawSource
  let h' := unaryAfter cellHead rawTarget
  let l := unaryAfter cellTail rawSource
  let l' := unaryAfter cellTail rawTarget
  let hr := unaryAfter cellHead (relatedRow h h')
  let tr := unaryAfter cellTail (relatedRow l l')
  let hs := binaryAfter equalityTest h h'
  let ts := binaryAfter equalityTest l l'
  let top := conjunction hr ts
  let tail := conjunction hs tr
  let shape := conjunction (unaryAfter cellGood rawSource) (unaryAfter cellGood rawTarget)
  let leftP := programGraph (exchangeProjection true H Dec Bag) (suc z) ![a,b]
  let rightP := programGraph (exchangeProjection false H Dec Bag) (suc z) ![t,u]
  have reported := keyReports prior old A B' key
  obtain ⟨ap⟩ := canonicalCell (body := B) (Γ := Γ) a t
  obtain ⟨bp⟩ := canonicalCell (body := B) (Γ := Γ) b u
  have aa := unaryGraph cellHead rawSource a A xs ⟨.conjunctionLeft (.conjunctionRight ap)⟩ reported.source
  have ab := unaryGraph cellHead rawTarget b B' xs ⟨.conjunctionLeft (.conjunctionRight bp)⟩ reported.target
  have ta := unaryGraph cellTail rawSource t A xs ⟨.conjunctionRight (.conjunctionRight ap)⟩ reported.source
  have tb := unaryGraph cellTail rawTarget u B' xs ⟨.conjunctionRight (.conjunctionRight bp)⟩ reported.target
  have selectedShape : G B Γ shape (suc z) xs := conjunctionAccept _ _ xs
    (unaryGraph cellGood rawSource (suc z) A xs ⟨.conjunctionLeft ap⟩ reported.source)
    (unaryGraph cellGood rawTarget (suc z) B' xs ⟨.conjunctionLeft bp⟩ reported.target)
  obtain ⟨ah,aTailBound⟩ := exact_OpenRawConsBounds B α Γ a t
  obtain ⟨bh,bt⟩ := exact_OpenRawConsBounds B α Γ b u
  have smallerHead := exact_OpenSparsePairStrict B α Γ a b A B' ah bh
  have smallerTail := exact_OpenSparsePairStrict B α Γ t u A B' aTailBound bt
  have earlierHead := strictTransport (pairTerm a b) (suc prior) (pairTerm a b) (pairTerm A B')
    ⟨refl _⟩ key smallerHead
  have earlierTail := strictTransport (pairTerm t u) (suc prior) (pairTerm t u) (pairTerm A B')
    ⟨refl _⟩ key smallerTail
  have linked := exact_OpenExchangeStageProjection false H Dec Bag B α Γ A B' prior old (suc z) key table
  have opened : G B Γ exchangeArgsStage (suc z) xs ↔ G B Γ (exchangeEither top tail) (suc z) xs :=
    ⟨successorBranchElim shape (constantZero 4) (exchangeEither top tail) (suc z) z xs selectedShape,
      successorBranchIntro shape (constantZero 4) (exchangeEither top tail) (suc z) z xs selectedShape⟩
  apply linked.trans
  apply opened.trans
  apply (exact_OpenExchangeConjunctiveEither hr ts tail B α Γ xs).trans
  apply exchangeMapDisjunction
  · intro Δ keep
    let move {φ : Formula α} (h : D B Γ φ) : D B Δ φ := h.map (Derivation.weakening keep)
    have headR := exact_OpenExchangeRankColumnLookup true H Dec Bag h h' B α Δ prior old a b (suc z)
      (move table) (move earlierHead) (move aa) (move ab)
    have tailE := exchangeSelectorEquality l l' xs t u (move ta) (move tb)
    exact exchangeMapConjunction hr ts xs leftP (eqn t u) headR tailE
  · intro Δ keep
    let move {φ : Formula α} (h : D B Γ φ) : D B Δ φ := h.map (Derivation.weakening keep)
    have headE := exchangeSelectorEquality h h' xs a b (move aa) (move ab)
    have tailR := exact_OpenExchangeRankColumnLookup false H Dec Bag l l' B α Δ prior old t u (suc z)
      (move table) (move earlierTail) (move ta) (move tb)
    exact exchangeMapConjunction hs tr xs (eqn a b) rightP headE tailR

private theorem listAlternativesRename (H : Program 2) (Dec : Program 1) (Bag : Program 2)
    {β : Type} (a b t u : OTerm α) (j : α → β) :
    (exchangeListAlternatives H Dec Bag a b t u).relabel j =
      exchangeListAlternatives H Dec Bag (a.relabel j) (b.relabel j) (t.relabel j) (u.relabel j) := by
  simp only [exchangeListAlternatives,disjRename,conjunctionRename,programRename,binaryInputsRename,sucRelabel,zRelabel,eqnRelabel]

theorem exact_OpenExchangeConsParts : OpenExchangeConsParts := by
  intro H Dec Bag B α Γ a b t u
  let prior := exchangePredecessor a t (rawCons b u)
  let stage := exchangeStage H Dec Bag
  let source := programGraph (exchangeProjection false H Dec Bag) (suc z) ![rawCons a t,rawCons b u]
  let result := exchangeListAlternatives H Dec Bag a b t u
  have key := exact_ExchangePredecessorReport B α Γ a t (rawCons b u)
  constructor
  · intro held
    apply programCases (scratchTable (constantOne 2) stage) ![prior,z,z] result
    intro β j Δ old keep table
    simp only [tripleInputsRename,zRelabel] at table
    have oldKey := renameInto key j Δ keep
    simp only [eqnRelabel,sucRelabel,typedPairRename,rawConsRename] at oldKey
    have edge := renameInto held j Δ keep
    simp only [programRename,binaryInputsRename,sucRelabel,zRelabel,rawConsRename] at edge
    simp only [result,listAlternativesRename]
    exact (atPair H Dec Bag (a.relabel j) (b.relabel j) (t.relabel j) (u.relabel j)
      (prior.relabel j) old oldKey table).mp edge
  · intro held
    apply programCases (scratchTable (constantOne 2) stage) ![prior,z,z] source
    intro β j Δ old keep table
    simp only [tripleInputsRename,zRelabel] at table
    have oldKey := renameInto key j Δ keep
    simp only [eqnRelabel,sucRelabel,typedPairRename,rawConsRename] at oldKey
    have edge := renameInto held j Δ keep
    simp only [listAlternativesRename] at edge
    simp only [source,programRename,binaryInputsRename,sucRelabel,zRelabel,rawConsRename]
    exact (atPair H Dec Bag (a.relabel j) (b.relabel j) (t.relabel j) (u.relabel j)
      (prior.relabel j) old oldKey table).mpr edge

#print axioms exchangeSelectorEquality
#print axioms exchangeMapDisjunction
#print axioms exchangeMapConjunction
#print axioms exact_OpenExchangeConsParts

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeListPartsProofV1
