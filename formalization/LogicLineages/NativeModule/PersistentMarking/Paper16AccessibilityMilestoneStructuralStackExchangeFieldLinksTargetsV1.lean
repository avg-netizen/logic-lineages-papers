module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeTermScopeTargetsV1

/-! The actual original field comparisons and earlier relations at a known exchange pair. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeFieldLinksTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z eqn)
open ID1Completion.InternalLessThan (constantOne)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalAuxExchangeMemoStepTargets (unaryAfter binaryAfter rawSource rawTarget)
open NumberedWindowInternalSparseFieldParser (scratchTable)
open NumberedWindowInternalSparseFieldCell (cellHead cellTail)
open NumberedWindowInternalSparsePair (pairTerm)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeMemoTargetsV2
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1
open Paper16AccessibilityMilestoneStructuralStackExchangeTermScopeTargetsV1 (packedEndpoint)

def comparedDeclaration (Dec : Program 1) : Program 2 :=
  .composition equalityTest
    ![.composition Dec (fun _ : Fin 1 => .projection 0),
      .composition Dec (fun _ : Fin 1 => .projection 1)]

def ExchangeFieldRuns : Prop :=
  ∀ (left right : Nat) (i : Nat) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (xs : Fin 4 → OTerm α) (fs gs : List (OTerm α)),
    i < fs.length → i < gs.length →
    G B Γ rawSource (packedEndpoint left fs) xs →
    G B Γ rawTarget (packedEndpoint right gs) xs →
    G B Γ (sourceField i) (fs.getD i z) xs ∧ G B Γ (targetField i) (gs.getD i z) xs

def ExchangeFieldsBinaryReport : Prop :=
  ∀ (P : Program 2) (i : Nat) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (xs : Fin 4 → OTerm α) (a b v : OTerm α),
    G B Γ (sourceField i) a xs → G B Γ (targetField i) b xs →
    (G B Γ (binaryAfter P (sourceField i) (targetField i)) v xs ↔ G B Γ P v ![a,b])

def ExchangeRecursiveFieldReport : Prop :=
  ∀ (terms : Bool) (H : Program 2) (Dec : Program 1) (Bag : Program 2)
    (left right i : Nat) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (prior old v : OTerm α) (fs gs : List (OTerm α)),
    let a := packedEndpoint left fs
    let b := packedEndpoint right gs
    let xs : Fin 4 → OTerm α := ![prior,old,z,z]
    D B Γ (eqn (suc prior) (pairTerm a b)) →
    G B Γ (scratchTable (constantOne 2) (exchangeStage H Dec Bag)) old ![prior,z,z] →
    G B Γ rawSource a xs →
    G B Γ rawTarget b xs →
    i < fs.length → i < gs.length →
    (G B Γ (relatedField terms i) v xs ↔
      G B Γ (exchangeProjection terms H Dec Bag) v ![fs.getD i z,gs.getD i z])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeFieldLinksTargetsV1
