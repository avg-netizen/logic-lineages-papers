module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeParallelReadTargetsV1

/-! The physical list column at two sparse cells opens to both related
children. A physically empty list cannot be related to a sparse cons. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeParallelListTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneSharedExchangeHeterogeneousMatrixTargetsV1 (imageRelation)
open Paper16AccessibilityMilestoneSharedExchangeParallelRelationTargetsV2 (parallelRelation)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)

def OpenParallelConsView : Prop :=
  ∀ (X : Program 2) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (a b left right : OTerm α),
    D B Γ (imageRelation (parallelRelation X) false (rawCons a left) (rawCons b right)) ↔
      D B Γ (imageRelation (parallelRelation X) true a b ⊓
        imageRelation (parallelRelation X) false left right)

def OpenParallelNilExclusion : Prop :=
  ∀ (X : Program 2) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (head tail : OTerm α),
    (D B Γ (imageRelation (parallelRelation X) false z (rawCons head tail)) →
      D B Γ (⊥ : Formula α)) ∧
    (D B Γ (imageRelation (parallelRelation X) false (rawCons head tail) z) →
      D B Γ (⊥ : Formula α))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeParallelListTargetsV1
