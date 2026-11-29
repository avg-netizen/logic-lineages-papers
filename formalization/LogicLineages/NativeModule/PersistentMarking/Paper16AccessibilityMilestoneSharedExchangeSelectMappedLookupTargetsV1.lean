module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectMatrixImagesTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectTapeProbesTargetsV1

/-! Choose the actual mapped parser and same-index outputs on one exact
source/image list and recover both genuine numbered/route image equations. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectMappedLookupTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalRawListRecursionSyntaxProof (dropGraph lookupGraph)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn z suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput)
open Paper16AccessibilityMilestoneWrappedJoinedSelectPrefixTermsTargetsV1 (rawSelectPrefixTerm)

structure SelectIndexedImage (M : Program 3) (B : Positive (Fin 1)) {α : Type} (Γ : List (Formula α))
    (arg depth index mapped picked decoded suffix image : OTerm α) : Prop where
  parsed : D B Γ (parserGraph (suc decoded) mapped)
  dropped : D B Γ (dropGraph suffix index decoded)
  nonzero : D B Γ ((eqn suffix z).not)
  lookup : D B Γ (lookupGraph image index decoded)
  member : D B Γ (memberGraph decoded image)
  matrix : D B Γ (matrixColumnReport true M arg depth picked image)

def OpenSelectMappedLookup : Prop :=
  ∀ (M : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (arg depth index picked source mapped code tail : OTerm α) (goal : Formula α),
    D B Γ (matrixColumnReport false M arg depth source mapped) →
    D B Γ (parserGraph (suc code) source) →
    D B Γ (dropGraph (suc tail) index code) →
    D B Γ (lookupGraph picked index code) →
    D B Γ (memberGraph code picked) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (decoded suffix image : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      SelectIndexedImage M B Δ (arg.relabel j) (depth.relabel j) (index.relabel j)
        (mapped.relabel j) (picked.relabel j) decoded suffix image →
      D B Δ (goal.relabel j)) → D B Γ goal

def OpenPreparedSelectMatrixReplay : Prop :=
  ∀ (M : Program 3) (domains : List Ty) (τ : Ty) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (arg depth index picked f ann label bs es code tail left right : OTerm α)
    (extra : Bool) (goal : Formula α),
    D B Γ (matrixColumnReport true M arg depth (labelOutput f ann (suc label) bs es) left) →
    D B Γ (matrixColumnReport true M arg depth (rawSelectPrefixTerm f label bs es τ picked domains) right) →
    D B Γ (parserGraph (suc code) (if extra then es else bs)) →
    D B Γ (dropGraph (suc tail) index code) →
    D B Γ (lookupGraph picked index code) →
    D B Γ (memberGraph code picked) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (mappedBs mappedEs decoded suffix image : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      D B Δ (eqn (left.relabel j) (labelOutput (f.relabel j) (ann.relabel j)
        (suc (label.relabel j)) mappedBs mappedEs)) →
      D B Δ (eqn (right.relabel j) (rawSelectPrefixTerm (f.relabel j) (label.relabel j) mappedBs mappedEs τ image domains)) →
      SelectIndexedImage M B Δ (arg.relabel j) (depth.relabel j) (index.relabel j)
        (if extra then mappedEs else mappedBs) (picked.relabel j) decoded suffix image →
      D B Δ (goal.relabel j)) → D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectMappedLookupTargetsV1
