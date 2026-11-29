module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeParallelArgumentTargetsV1
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalStrongInductionDefinitions

/-! Physical paired induction for typed parallel least preservation.
The induction hypothesis is quantified over actual source/target Q,
context/type and original positive L output, never numeric calibration. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleTypedParallelInductionTargetsV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalClosedPrograms (allBlock)
open ID1Completion.InternalStrongInduction (below)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)
open Paper16AccessibilityMilestoneSharedExchangeHeterogeneousMatrixTargetsV1 (imageRelation)
open Paper16AccessibilityMilestoneSharedExchangeParallelRelationTargetsV2 (parallelRelation)
open Paper16AccessibilityMilestoneSharedExchangeParallelArgumentTargetsV1 (TypedParallelLeastAt)

def typedParallelBefore {α : Type} (Q L : Program 3) (X : Program 2)
    (key : OTerm α) (v : Fin 5 → OTerm α) : Formula α :=
  eqn (pairTerm (v 2) (v 3)) key ⊓
    (windowAt Q (v 0) (v 1) (v 2) ⊓ (windowAt Q (v 0) (v 1) (v 3) ⊓
      (imageRelation (parallelRelation X) true (v 2) (v 3) ⊓
        programGraph L (suc (v 4)) ![v 0,v 1,v 2])))

def typedParallelLaw {α : Type} (Q L : Program 3) (X : Program 2)
    (key : OTerm α) (v : Fin 5 → OTerm α) : Formula α :=
  (typedParallelBefore Q L X key v).imp (programGraph L (suc (v 4)) ![v 0,v 1,v 3])

def typedParallelBody {α : Type} (Q L : Program 3) (X : Program 2)
    (key : OTerm α) : Formula (α ⊕ Fin 5) :=
  typedParallelLaw Q L X (key.relabel Sum.inl) (fun i => .var (.inr i))

def typedParallelAt {α : Type} (Q L : Program 3) (X : Program 2) (key : OTerm α) : Formula α :=
  allBlock (typedParallelBody Q L X key)

def typedParallelPredicate {α : Type} (Q L : Program 3) (X : Program 2) : Formula (α ⊕ Fin 1) :=
  typedParallelAt Q L X (.var (.inr 0))

def typedParallelBelow {α : Type} (Q L : Program 3) (X : Program 2) (key : OTerm α) : Formula α :=
  below (typedParallelPredicate Q L X) key

def TypedParallelStep (Q L : Program 3) (X : Program 2) : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx ty x y selected : OTerm α),
    D B Γ (typedParallelBelow Q L X (pairTerm x y)) →
    D B Γ (windowAt Q ctx ty x) → D B Γ (windowAt Q ctx ty y) →
    D B Γ (imageRelation (parallelRelation X) true x y) →
    G B Γ L (suc selected) ![ctx,ty,x] → G B Γ L (suc selected) ![ctx,ty,y]

def TypedParallelFromStep : Prop :=
  ∀ (Q L : Program 3) (X : Program 2), TypedParallelStep Q L X → TypedParallelLeastAt Q L X

def PreviousTypedParallelLeast : Prop :=
  ∀ (Q L : Program 3) (X : Program 2) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (key ctx ty x y selected : OTerm α),
    D B Γ (ltF (pairTerm x y) key) → D B Γ (typedParallelBelow Q L X key) →
    D B Γ (windowAt Q ctx ty x) → D B Γ (windowAt Q ctx ty y) →
    D B Γ (imageRelation (parallelRelation X) true x y) →
    G B Γ L (suc selected) ![ctx,ty,x] → G B Γ L (suc selected) ![ctx,ty,y]

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleTypedParallelInductionTargetsV1
