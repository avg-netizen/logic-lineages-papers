module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackRawRankMemoProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackRawRankProjectionProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypedMemoChildClosedProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairGraphProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawTickShapeEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenCellProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

/-! Actual open pair-rank selection and earlier columns on the original two-column exchange programs.
Frozen target SHA-256 `4e38250adfb816db209d029eb41a91096975c1b735d623be6259a8edbf5aa66d`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (constantZero branch conjunction)
open ID1Completion.InternalAcceptanceBranchProof (successorBranchIntro)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue conjunctionRecover conjunctionAccept)
open ID1Completion.InternalAcceptanceSupportProof (programCases compositionRecover)
open ID1Completion.InternalControlGraphSupportProof (projectionValue compositionValue programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalAuxExchangeMemoStepTargets (binaryAfter goodKey)
open NumberedWindowInternalAuxExchangeMemoOpenStepCodeProof (binaryGraph keyReports)
open NumberedWindowInternalLiteralTypedMemoChildClosedProof (typedPairRename)
open NumberedWindowInternalSparseFieldCell (cellHead cellTail)
open NumberedWindowInternalSparseFieldParser (scratchTable scratchRow)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePair (pair pairTerm)
open NumberedWindowInternalSparsePairGraphProof (pairGraph)
open NumberedWindowInternalSparsePathEnvelope (applyUnary)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (makeUnary)
open NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof (oneRename)
open NumberedWindowInternalSparseRawTickShapeEmitterProof (consOfGraph)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackRawRankMemoProofV1 (exact_RawRankStep)
open Paper16AccessibilityMilestoneStructuralStackRawRankProjectionTargetsV1 (selectedRawRow)
open Paper16AccessibilityMilestoneStructuralStackRawRankProjectionProofV1
  (exact_RawRankSelectedRow exact_RawRankColumnLookup)
open Paper16AccessibilityMilestoneStructuralStackExchangeMemoTargetsV2
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem unaryInput {n : Nat} (V : Program 1) (p : Program n)
    (out a : OTerm α) (xs : Fin n → OTerm α) (pack : G B Γ p a xs) :
    G B Γ (.composition V (fun _ : Fin 1 => p)) out xs ↔ G B Γ V out ![a] := by
  have reported (j : Fin 1) : G B Γ p ((![a] : Fin 1 → OTerm α) j) xs := by
    obtain rfl := Fin.eq_zero j
    exact pack
  exact ⟨fun h => compositionRecover V (fun _ : Fin 1 => p) out xs ![a] h reported,
    fun h => compositionValue V (fun _ : Fin 1 => p) out xs ![a] h reported⟩

private theorem selectedPair (H : Program 2) (Dec : Program 1) (Bag : Program 2) (a b value : OTerm α) :
    let R := exchangeStage H Dec Bag
    G B Γ (exchangeRow H Dec Bag) value ![a,b] ↔
      G B Γ (selectedRawRow (constantOne 2) R) value ![pairTerm a b] := by
  intro R
  let tape : Fin 2 → OTerm α := ![a,b]
  let ps : Fin 3 → Program 2 := ![pair,constantZero 2,constantZero 2]
  let vals : Fin 3 → OTerm α := ![pairTerm a b,z,z]
  have reports (i : Fin 3) : G B Γ (ps i) (vals i) tape :=
    Fin.cases (pairGraph a b) (Fin.cases (constantZeroValue tape)
      (Fin.cases (constantZeroValue tape) (fun k => Fin.elim0 k))) i
  have keep := exact_RawRankSelectedRow (constantOne 2) R B α Γ (pairTerm a b) value
  exact ⟨fun h => keep.mpr (compositionRecover (scratchRow (constantOne 2) R) ps value tape vals h reports),
    fun h => compositionValue (scratchRow (constantOne 2) R) ps value tape vals (keep.mp h) reports⟩

theorem exact_OpenExchangeRowProjection : OpenExchangeRowProjection := by
  intro terms H Dec Bag B α Γ a b t l row
  obtain ⟨known⟩ := canonicalCell (body := B) (Γ := Γ) t l
  cases terms
  · exact (unaryInput cellTail (exchangeRow H Dec Bag) l (rawCons t l) ![a,b] row).mpr
      ⟨.conjunctionRight (.conjunctionRight known)⟩
  · exact (unaryInput cellHead (exchangeRow H Dec Bag) t (rawCons t l) ![a,b] row).mpr
      ⟨.conjunctionLeft (.conjunctionRight known)⟩

theorem exact_OpenExchangeColumnGuards : OpenExchangeColumnGuards := by
  intro terms V H Dec Bag B α Γ a b
  let p : Program 2 := .composition V (fun _ : Fin 1 => .projection 0)
  let q : Program 2 := .composition V (fun _ : Fin 1 => .projection 1)
  let r := exchangeProjection terms H Dec Bag
  let xs : Fin 2 → OTerm α := ![a,b]
  have left := unaryInput (B := B) (Γ := Γ) V (.projection 0) (suc z) a xs (projectionValue 0 xs)
  have right := unaryInput (B := B) (Γ := Γ) V (.projection 1) (suc z) b xs (projectionValue 1 xs)
  constructor
  · intro held
    obtain ⟨h⟩ := conjunctionRecover p (conjunction q r) xs held
    obtain ⟨tail⟩ := conjunctionRecover q r xs ⟨.conjunctionRight h⟩
    exact ⟨left.mp ⟨.conjunctionLeft h⟩,right.mp ⟨.conjunctionLeft tail⟩,⟨.conjunctionRight tail⟩⟩
  · rintro ⟨ha,hb,hr⟩
    exact conjunctionAccept p _ xs (left.mpr ha) (conjunctionAccept q r xs (right.mpr hb) hr)

theorem exact_OpenExchangeRankRow : OpenExchangeRankRow := by
  intro H Dec Bag B α Γ a b prior old row R eq table
  let Base := constantOne 2
  let raw := scratchRow Base R
  have read := selectedPair (B := B) (Γ := Γ) H Dec Bag a b row
  have rank := exact_RawRankSelectedRow Base R B α Γ (pairTerm a b) row
  have next := exact_RawRankStep Base R B α Γ prior old row table
  have toward (fromKey toKey : OTerm α) (same : D B Γ (eqn fromKey toKey)) :
      G B Γ raw row ![fromKey,z,z] → G B Γ raw row ![toKey,z,z] :=
    inputsTransport raw row ![fromKey,z,z] ![toKey,z,z]
      (fun k => Fin.cases same (Fin.cases ⟨refl z⟩ (Fin.cases ⟨refl z⟩ (fun i => Fin.elim0 i))) k)
  exact ⟨fun h => next.mpr (toward _ _ (eq.map symm) (rank.mp (read.mp h))),
    fun h => read.mpr (rank.mpr (toward _ _ eq (next.mp h)))⟩

theorem exact_OpenExchangeRankColumns : OpenExchangeRankColumns := by
  intro H Dec Bag B α Γ a b prior old t l R eq table h k
  let xs : Fin 4 → OTerm α := ![prior,old,z,z]
  have known := keyReports prior old a b eq
  have row := consOfGraph (exchangeTermStage H Dec Bag) exchangeArgsStage t l xs h k
  have selected := successorBranchIntro goodKey (constantZero 4) _ (rawCons t l) z xs known.valid row
  exact (exact_OpenExchangeRankRow H Dec Bag B α Γ a b prior old (rawCons t l) eq table).mpr selected

private theorem projectionAt (terms : Bool) (H : Program 2) (Dec : Program 1) (Bag : Program 2)
    (a b value : OTerm α) :
    let col := if terms then cellHead else cellTail
    let S := selectedRawRow (constantOne 2) (exchangeStage H Dec Bag)
    G B Γ (applyUnary col S) value ![pairTerm a b] ↔
      G B Γ (exchangeProjection terms H Dec Bag) value ![a,b] := by
  intro col S
  let P := exchangeProjection terms H Dec Bag
  have pay (goal : Formula α)
      (use : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (row : OTerm β),
        (∀ p ∈ Γ, p.relabel j ∈ Δ) →
        G B Δ (exchangeRow H Dec Bag) row ![a.relabel j,b.relabel j] →
        G B Δ S row ![pairTerm (a.relabel j) (b.relabel j)] →
        D B Δ (goal.relabel j)) :
      D B Γ goal := by
    apply programCases (exchangeRow H Dec Bag) ![a,b] goal
    intro β j Δ row keep reported
    simp only [binaryInputsRename] at reported
    exact use β j Δ row keep reported ((selectedPair H Dec Bag (a.relabel j) (b.relabel j) row).mp reported)
  constructor
  · intro held
    apply pay (programGraph P value ![a,b])
    intro β j Δ row keep reported selected
    have saved := renameInto held j Δ keep
    simp only [programRename,oneRename,typedPairRename] at saved
    simp only [programRename,binaryInputsRename]
    have result := (unaryInput col S (value.relabel j) row ![pairTerm (a.relabel j) (b.relabel j)] selected).mp saved
    exact (unaryInput col (exchangeRow H Dec Bag) (value.relabel j) row ![a.relabel j,b.relabel j] reported).mpr result
  · intro held
    apply pay (programGraph (applyUnary col S) value ![pairTerm a b])
    intro β j Δ row keep reported selected
    have saved := renameInto held j Δ keep
    simp only [programRename,binaryInputsRename] at saved
    simp only [programRename,oneRename,typedPairRename]
    have result := (unaryInput col (exchangeRow H Dec Bag) (value.relabel j) row ![a.relabel j,b.relabel j] reported).mp saved
    exact makeUnary col S (value.relabel j) (pairTerm (a.relabel j) (b.relabel j)) row result selected

theorem exact_OpenExchangeRankColumnLookup : OpenExchangeRankColumnLookup := by
  intro terms H Dec Bag p q B α Γ prior old a b value table less left right
  let R := exchangeStage H Dec Bag
  let xs : Fin 4 → OTerm α := ![prior,old,z,z]
  let col := if terms then cellHead else cellTail
  have key := binaryGraph pair p q (pairTerm a b) a b xs (pairGraph a b) left right
  have linked := exact_RawRankColumnLookup (constantOne 2) R (binaryAfter pair p q) col B α Γ
    prior old (pairTerm a b) value table less key
  exact linked.trans (projectionAt terms H Dec Bag a b value)

#print axioms exact_OpenExchangeRowProjection
#print axioms exact_OpenExchangeColumnGuards
#print axioms exact_OpenExchangeRankRow
#print axioms exact_OpenExchangeRankColumns
#print axioms exact_OpenExchangeRankColumnLookup

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoProofV1
