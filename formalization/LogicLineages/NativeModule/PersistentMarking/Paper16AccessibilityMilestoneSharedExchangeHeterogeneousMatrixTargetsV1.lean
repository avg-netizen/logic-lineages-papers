module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeInductionTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeTermScopeTargetsV1

/-! Relational preservation by the actual singleton matrix with two distinct inputs.
The term and argument relations express composition across every changed child.
An individual raw exchange edge cannot in general express that relation. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeHeterogeneousMatrixTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalClosedPrograms (allBlock)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalStrongInduction (below)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalCoverNumberedLayerTargets (numberedTerm)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (boundTerm)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeInductionTargetsV1
  (ExchangeImagePrograms imageSyntax)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)

def imageRelation {α : Type} (R : Bool → Program 2) (isTerm : Bool) (x y : OTerm α) : Formula α :=
  programGraph (R isTerm) (suc z) ![x,y]

structure MatrixRelationCongruence (R : Bool → Program 2) : Prop where
  equal : ∀ (isTerm : Bool) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (x y : OTerm α), D B Γ (eqn x y) → D B Γ (imageRelation R isTerm x y)
  lambda : ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (dom x y : OTerm α),
    D B Γ (imageRelation R true x y) →
    D B Γ (imageRelation R true (lambdaTerm dom x) (lambdaTerm dom y))
  ordinary : ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (head x y : OTerm α),
    D B Γ (imageRelation R false x y) →
    D B Γ (imageRelation R true (namedTerm 4 head x) (namedTerm 4 head y))
  numbered : ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (head ty stamp xs ys extra extra' : OTerm α),
    D B Γ (imageRelation R false xs ys) → D B Γ (imageRelation R false extra extra') →
    D B Γ (imageRelation R true (numberedTerm head ty stamp xs extra)
      (numberedTerm head ty stamp ys extra'))
  aux : ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (dom cod x y a b : OTerm α),
    D B Γ (imageRelation R true x y) → D B Γ (imageRelation R true a b) →
    D B Γ (imageRelation R true (auxiliaryTerm dom cod x a) (auxiliaryTerm dom cod y b))
  cons : ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (x y xs ys : OTerm α),
    D B Γ (imageRelation R true x y) → D B Γ (imageRelation R false xs ys) →
    D B Γ (imageRelation R false (rawCons x xs) (rawCons y ys))

def BoundMatrixRelationAt (F : Program 3) (R : Bool → Program 2)
    (B : Positive (Fin 1)) {α : Type} (Γ : List (Formula α)) (a b : OTerm α) : Prop :=
  ∀ (β : Type) (j : α → β) (Δ : List (Formula β))
    (depth ty index x y : OTerm β), (∀ φ ∈ Γ, φ.relabel j ∈ Δ) →
    D B Δ (matrixColumnReport true F (a.relabel j) depth (boundTerm ty index) x) →
    D B Δ (matrixColumnReport true F (b.relabel j) depth (boundTerm ty index) y) →
    D B Δ (imageRelation R true x y)

def matrixRelationLaw {α : Type} (P : ExchangeImagePrograms) (R : Bool → Program 2)
    (isTerm : Bool) (a b raw : OTerm α) (v : Fin 3 → OTerm α) : Formula α :=
  (unary (imageSyntax P isTerm) (suc z) raw ⊓
    (matrixColumnReport isTerm P.bound a (v 0) raw (v 1) ⊓
      matrixColumnReport isTerm P.bound b (v 0) raw (v 2))).imp
    (imageRelation R isTerm (v 1) (v 2))

def matrixRelationBody {α : Type} (P : ExchangeImagePrograms) (R : Bool → Program 2)
    (isTerm : Bool) (a b raw : OTerm α) : Formula (α ⊕ Fin 3) :=
  matrixRelationLaw P R isTerm (a.relabel Sum.inl) (b.relabel Sum.inl)
    (raw.relabel Sum.inl) (fun i => .var (.inr i))

def matrixRelationAt {α : Type} (P : ExchangeImagePrograms) (R : Bool → Program 2)
    (a b raw : OTerm α) : Formula α :=
  allBlock (matrixRelationBody P R true a b raw) ⊓ allBlock (matrixRelationBody P R false a b raw)

def matrixRelationPredicate {α : Type} (P : ExchangeImagePrograms) (R : Bool → Program 2)
    (a b : OTerm α) : Formula (α ⊕ Fin 1) :=
  matrixRelationAt P R (a.relabel Sum.inl) (b.relabel Sum.inl) (.var (.inr 0))

def matrixRelationBefore {α : Type} (P : ExchangeImagePrograms) (R : Bool → Program 2)
    (a b raw : OTerm α) : Formula α :=
  below (matrixRelationPredicate P R a b) raw

def HeterogeneousMatrixStep : Prop :=
  ∀ (P : ExchangeImagePrograms) (R : Bool → Program 2), MatrixRelationCongruence R →
  ∀ (isTerm : Bool) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (a b raw depth x y : OTerm α),
    BoundMatrixRelationAt P.bound R B Γ a b →
    D B Γ (matrixRelationBefore P R a b raw) →
    D B Γ (unary (imageSyntax P isTerm) (suc z) raw) →
    D B Γ (matrixColumnReport isTerm P.bound a depth raw x) →
    D B Γ (matrixColumnReport isTerm P.bound b depth raw y) →
    D B Γ (imageRelation R isTerm x y)

def OpenHeterogeneousMatrixRelation : Prop :=
  ∀ (P : ExchangeImagePrograms) (R : Bool → Program 2), MatrixRelationCongruence R →
  ∀ (isTerm : Bool) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (a b raw depth x y : OTerm α),
    BoundMatrixRelationAt P.bound R B Γ a b →
    D B Γ (unary (imageSyntax P isTerm) (suc z) raw) →
    D B Γ (matrixColumnReport isTerm P.bound a depth raw x) →
    D B Γ (matrixColumnReport isTerm P.bound b depth raw y) →
    D B Γ (imageRelation R isTerm x y)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeHeterogeneousMatrixTargetsV1
