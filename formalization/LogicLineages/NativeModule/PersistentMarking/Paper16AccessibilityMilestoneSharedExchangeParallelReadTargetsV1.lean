module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeParallelRelationTargetsV2
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedValidityTargets

/-! Physical observations of the raw parallel relation. The base
retains original raw exchange in both directions. Recursive observations
retain every original annotation and each actually related child. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeParallelReadTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn z suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCoverSelectedValidityTargets (layout)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneSharedExchangeHeterogeneousMatrixTargetsV1 (imageRelation)
open Paper16AccessibilityMilestoneSharedExchangeParallelRelationTargetsV2
  (parallelLeaf parallelRelation parallelLookup)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)
open Paper16AccessibilityMilestoneStructuralStackExchangeTermScopeTargetsV1 (packedEndpoint)

def parallelLeafView {α : Type} (X : Program 2) (flag : Bool) (a b : OTerm α) : Formula α :=
  eqn a b ⊔ (if flag then
    programGraph X (suc z) ![a,b] ⊓ programGraph X (suc z) ![b,a]
    else ⊥)

def parallelRecursiveTermView {α : Type} (X : Program 2) (left right : Nat)
    (fs gs : List (OTerm α)) : Formula α :=
  if left ≠ right then ⊥ else
    let eq i := eqn (fs.getD i z) (gs.getD i z)
    let recurse flag i := imageRelation (parallelRelation X) flag (fs.getD i z) (gs.getD i z)
    match left with
    | 2 => eq 0 ⊓ recurse true 1
    | 4 => eq 0 ⊓ recurse false 1
    | 5 => eq 0 ⊓ (eq 1 ⊓ (eq 2 ⊓ (recurse false 3 ⊓ recurse false 4)))
    | 6 => eq 0 ⊓ (eq 1 ⊓ (recurse true 2 ⊓ recurse true 3))
    | _ => ⊥

def OpenParallelLeafView : Prop :=
  ∀ (X : Program 2) (flag : Bool) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (a b : OTerm α),
    G B Γ (parallelLeaf X flag) (suc z) ![a,b] ↔ D B Γ (parallelLeafView X flag a b)

def OpenParallelRecursiveTermView : Prop :=
  ∀ (X : Program 2) (left right arity arity' : Nat)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (fs gs : List (OTerm α)),
    (left,arity) ∈ layout → (right,arity') ∈ layout →
    fs.length = arity → gs.length = arity' →
    (G B Γ (parallelLookup X true) (suc z) ![packedEndpoint left fs,packedEndpoint right gs] ↔
      D B Γ (parallelRecursiveTermView X left right fs gs))

def OpenParallelRecursiveListView : Prop :=
  ∀ (X : Program 2) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (head head' tail tail' : OTerm α),
    G B Γ (parallelLookup X false) (suc z) ![rawCons head tail,rawCons head' tail'] ↔
    D B Γ (imageRelation (parallelRelation X) true head head' ⊓
      imageRelation (parallelRelation X) false tail tail')

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeParallelReadTargetsV1
