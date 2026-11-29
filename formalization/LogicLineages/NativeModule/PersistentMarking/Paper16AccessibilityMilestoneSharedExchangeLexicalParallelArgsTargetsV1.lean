module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeParallelListTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalArgsConsSourceTargetsV1
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalOrderSyntaxProof

/-! Both original lexical argument lists expose matching physical shapes
and both independently reported lexical head and tail types. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeLexicalParallelArgsTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1
  (typedTermPrograms typedArgsPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (LexicalPrograms lexicalReport)
open Paper16AccessibilityMilestoneSharedExchangeHeterogeneousMatrixTargetsV1 (imageRelation)
open Paper16AccessibilityMilestoneSharedExchangeParallelRelationTargetsV2 (parallelRelation)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)

structure LexicalParallelConsRows (P A : LexicalPrograms) (Raw : Program 2)
    (B : Positive (Fin 1)) {α : Type} (Γ : List (Formula α))
    (ctx left right lt rt a l b r atype ltypes btype rtypes : OTerm α) : Prop where
  leftShape : D B Γ (eqn left (rawCons a l))
  rightShape : D B Γ (eqn right (rawCons b r))
  leftTypes : D B Γ (eqn lt (rawCons atype ltypes))
  rightTypes : D B Γ (eqn rt (rawCons btype rtypes))
  leftHead : D B Γ (lexicalReport P ctx a atype)
  rightHead : D B Γ (lexicalReport P ctx b btype)
  leftTail : D B Γ (lexicalReport A ctx l ltypes)
  rightTail : D B Γ (lexicalReport A ctx r rtypes)
  headRelation : D B Γ (imageRelation (parallelRelation Raw) true a b)
  tailRelation : D B Γ (imageRelation (parallelRelation Raw) false l r)
  headRank : D B Γ (ltF (pairTerm a b) (pairTerm left right))
  tailRank : D B Γ (ltF (pairTerm l r) (pairTerm left right))

def OpenLexicalParallelArgs : Prop :=
  ∀ (s : Settings) (F Decl DA R TV HV : Program 1) (Raw : Program 2)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx left right leftTypes rightTypes : OTerm α) (goal : Formula α),
    let P := typedTermPrograms s F Decl DA R TV HV
    let A := typedArgsPrograms s F Decl DA R TV HV
    D B Γ (lexicalReport A ctx left leftTypes) →
    D B Γ (lexicalReport A ctx right rightTypes) →
    D B Γ (imageRelation (parallelRelation Raw) false left right) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (eqn (left.relabel j) z) → D B Δ (eqn (right.relabel j) z) →
      D B Δ (goal.relabel j)) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β))
      (a l b r atype ltypes btype rtypes : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      LexicalParallelConsRows P A Raw B Δ (ctx.relabel j) (left.relabel j) (right.relabel j)
        (leftTypes.relabel j) (rightTypes.relabel j) a l b r atype ltypes btype rtypes →
      D B Δ (goal.relabel j)) →
    D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeLexicalParallelArgsTargetsV1
