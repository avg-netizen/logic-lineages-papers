module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeHeterogeneousBoundTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackRawRankProjectionTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeTermScopeTargetsV1

/-! Parallel changes of several occurrences of a substituted raw
argument. Each elementary leaf is equality or original bidirectional
raw exchange. A successful recursive row compares both changed children. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeParallelRelationTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch constantZero conjunction)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn z suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalAuxExchangeMemoStepTargets (binaryAfter unaryAfter goodKey rawSource rawTarget)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalSparseFieldCell (cellGood cellHead cellTail)
open NumberedWindowInternalSparseFieldParser (scratchTable)
open NumberedWindowInternalSparsePair (pair pairTerm)
open NumberedWindowInternalSparsePathEnvelope (applyUnary)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneSharedExchangeHeterogeneousBoundTargetsV1 (ContainsRawBothWays)
open Paper16AccessibilityMilestoneSharedExchangeHeterogeneousMatrixTargetsV1 (MatrixRelationCongruence)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeMemoTargetsV2
  (exchangeEither exchangeTermRoute equalField relatedRow sourceField targetField)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)
open Paper16AccessibilityMilestoneStructuralStackExchangeTermScopeTargetsV1 (packedEndpoint)
open Paper16AccessibilityMilestoneStructuralStackRawRankProjectionTargetsV1 (selectedRawRow)

def reverseRaw (X : Program 2) : Program 2 := .composition X ![.projection 1,.projection 0]

def parallelLeaf (X : Program 2) (isTerm : Bool) : Program 2 :=
  branch equalityTest (if isTerm then conjunction X (reverseRaw X) else constantZero 2) (constantOne 2)

def parallelChild (X : Program 2) (flag : Bool) (p q : Program 4) : Program 4 :=
  exchangeEither (binaryAfter (parallelLeaf X flag) p q)
    (unaryAfter (if flag then cellHead else cellTail) (relatedRow p q))

def parallelField (X : Program 2) (flag : Bool) (n : Nat) : Program 4 :=
  parallelChild X flag (sourceField n) (targetField n)

def parallelTermRoutes (X : Program 2) : List (Nat × Program 4) :=
  [(2,conjunction (equalField 0) (parallelField X true 1)),
   (4,conjunction (equalField 0) (parallelField X false 1)),
   (5,conjunction (equalField 0) (conjunction (equalField 1) (conjunction (equalField 2)
       (conjunction (parallelField X false 3) (parallelField X false 4))))),
   (6,conjunction (equalField 0) (conjunction (equalField 1)
       (conjunction (parallelField X true 2) (parallelField X true 3))))]

def parallelArgsAtCell (X : Program 2) : Program 4 :=
  conjunction
    (parallelChild X true (unaryAfter cellHead rawSource) (unaryAfter cellHead rawTarget))
    (parallelChild X false (unaryAfter cellTail rawSource) (unaryAfter cellTail rawTarget))

def parallelArguments (X : Program 2) : Program 4 :=
  branch (conjunction (unaryAfter cellGood rawSource) (unaryAfter cellGood rawTarget))
    (constantZero 4) (parallelArgsAtCell X)

def parallelStage (X : Program 2) : Program 4 :=
  branch goodKey (constantZero 4)
    (consOf (exchangeTermRoute (parallelTermRoutes X)) (parallelArguments X))

def parallelLookup (X : Program 2) (flag : Bool) : Program 2 :=
  .composition (applyUnary (if flag then cellHead else cellTail)
    (selectedRawRow (constantOne 2) (parallelStage X))) (fun _ : Fin 1 => pair)

def parallelRelation (X : Program 2) (flag : Bool) : Program 2 :=
  branch (parallelLeaf X flag) (parallelLookup X flag) (constantOne 2)

def OpenParallelLeaf : Prop :=
  ∀ (X : Program 2) (flag : Bool) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (a b : OTerm α),
    let zero := G B Γ (parallelLeaf X flag) z ![a,b]
    let one := G B Γ (parallelLeaf X flag) (suc z) ![a,b]
    (D B Γ (eqn a b) → one) ∧
    (flag = true → G B Γ X (suc z) ![a,b] → G B Γ X (suc z) ![b,a] → one) ∧
    (D B Γ (programGraph (parallelLeaf X flag) (suc z) ![a,b]).not → zero)

def OpenParallelRelationColumn : Prop :=
  ∀ (X : Program 2) (flag : Bool) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (a b prior old : OTerm α),
    D B Γ (eqn (suc prior) (pairTerm a b)) →
    G B Γ (scratchTable (constantOne 2) (parallelStage X)) old ![prior,z,z] →
    (G B Γ (parallelLookup X flag) (suc z) ![a,b] ↔
      G B Γ (if flag then exchangeTermRoute (parallelTermRoutes X) else parallelArguments X)
        (suc z) ![prior,old,z,z])

def OpenParallelChildLookup : Prop :=
  ∀ (X : Program 2) (flag : Bool) (p q : Program 4)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (a b prior old : OTerm α),
    G B Γ (scratchTable (constantOne 2) (parallelStage X)) old ![prior,z,z] →
    D B Γ (ltF (pairTerm a b) (suc prior)) →
    G B Γ p a ![prior,old,z,z] → G B Γ q b ![prior,old,z,z] →
    (G B Γ (parallelChild X flag p q) (suc z) ![prior,old,z,z] ↔
      G B Γ (parallelRelation X flag) (suc z) ![a,b])

def OpenParallelMatrixRelation : Prop :=
  ∀ (X : Program 2), MatrixRelationCongruence (parallelRelation X) ∧
    ContainsRawBothWays (parallelRelation X) X

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeParallelRelationTargetsV2
