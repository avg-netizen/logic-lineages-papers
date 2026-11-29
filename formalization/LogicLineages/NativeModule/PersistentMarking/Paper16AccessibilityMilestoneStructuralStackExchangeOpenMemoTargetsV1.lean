module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeMemoTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackRawRankProjectionTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeMemoOpenStepCodeProof

/-! Read and introduce the same original exchange pair row, selected column, and strictly earlier column. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalAuxExchangeMemoStepTargets (binaryAfter)
open NumberedWindowInternalSparseFieldCell (cellHead cellTail)
open NumberedWindowInternalSparseFieldParser (scratchTable scratchRow)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparsePair (pair pairTerm)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeMemoTargetsV2

abbrev D (B : Positive (Fin 1)) {α : Type} (Γ : List (Formula α)) (φ : Formula α) :=
  Nonempty (Derivation B Γ φ)

def exchangeProjection (terms : Bool) (H : Program 2) (Dec : Program 1) (Bag : Program 2) : Program 2 :=
  .composition (if terms then cellHead else cellTail) (fun _ : Fin 1 => exchangeRow H Dec Bag)

def OpenExchangeRowProjection : Prop :=
  ∀ (terms : Bool) (H : Program 2) (Dec : Program 1) (Bag : Program 2)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (a b t l : OTerm α),
    G B Γ (exchangeRow H Dec Bag) (rawCons t l) ![a,b] →
    G B Γ (exchangeProjection terms H Dec Bag) (if terms then t else l) ![a,b]

def OpenExchangeColumnGuards : Prop :=
  ∀ (terms : Bool) (V : Program 1) (H : Program 2) (Dec : Program 1) (Bag : Program 2)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (a b : OTerm α),
    (G B Γ (exchangeColumn terms V H Dec Bag) (suc z) ![a,b] ↔
      D B Γ (unary V (suc z) a) ∧ D B Γ (unary V (suc z) b) ∧
      G B Γ (exchangeProjection terms H Dec Bag) (suc z) ![a,b])

def OpenExchangeRankRow : Prop :=
  ∀ (H : Program 2) (Dec : Program 1) (Bag : Program 2)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (a b prior old row : OTerm α),
    let R := exchangeStage H Dec Bag
    D B Γ (eqn (suc prior) (pairTerm a b)) →
    G B Γ (scratchTable (constantOne 2) R) old ![prior,z,z] →
    (G B Γ (exchangeRow H Dec Bag) row ![a,b] ↔
      G B Γ R row ![prior,old,z,z])

def OpenExchangeRankColumns : Prop :=
  ∀ (H : Program 2) (Dec : Program 1) (Bag : Program 2)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (a b prior old t l : OTerm α),
    let R := exchangeStage H Dec Bag
    D B Γ (eqn (suc prior) (pairTerm a b)) →
    G B Γ (scratchTable (constantOne 2) R) old ![prior,z,z] →
    G B Γ (exchangeTermStage H Dec Bag) t ![prior,old,z,z] →
    G B Γ exchangeArgsStage l ![prior,old,z,z] →
    G B Γ (exchangeRow H Dec Bag) (rawCons t l) ![a,b]

def OpenExchangeRankColumnLookup : Prop :=
  ∀ (terms : Bool) (H : Program 2) (Dec : Program 1) (Bag : Program 2) (p q : Program 4)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (prior old a b value : OTerm α),
    G B Γ (scratchTable (constantOne 2) (exchangeStage H Dec Bag)) old ![prior,z,z] →
    D B Γ (ltF (pairTerm a b) (suc prior)) →
    G B Γ p a ![prior,old,z,z] →
    G B Γ q b ![prior,old,z,z] →
    (G B Γ (NumberedWindowInternalAuxExchangeMemoStepTargets.unaryAfter
        (if terms then cellHead else cellTail) (relatedRow p q)) value ![prior,old,z,z] ↔
      G B Γ (exchangeProjection terms H Dec Bag) value ![a,b])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1
