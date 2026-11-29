module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeListPartsTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePair
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionDefinitions
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListCodecSupportProof

/-! Reconstruct an original sparse list before a suffix using an actual
decoded dense scratch prefix. The original dense append must not be
silently applied to the sparse squared-sum source encoding. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleSparseListContextTargetsV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open ID1Completion.InternalRawListRecursion (listRec)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePair (fieldCons)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (exchangeProjection)

def sparsePrependStep : Program 3 :=
  .composition fieldCons ![.projection 0,.projection 1]

def sparsePrepend : Program 2 := listRec (.projection (0 : Fin 1)) sparsePrependStep

def filledSlot : Program 3 :=
  .composition sparsePrepend ![.projection 0,.composition fieldCons ![.projection 1,.projection 2]]

def OpenSparsePrependRows : Prop :=
  (∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (suffix : OTerm α),
    G B Γ sparsePrepend suffix ![z,suffix]) ∧
  (∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (prefix head tail suffix tailOut : OTerm α),
    Nonempty (Derivation B Γ (consGraph prefix head tail)) →
    G B Γ sparsePrepend tailOut ![tail,suffix] →
    G B Γ sparsePrepend (rawCons head tailOut) ![prefix,suffix])

def OpenExchangeSparsePrepend : Prop :=
  ∀ (H : Program 2) (Decl : Program 1) (Bag : Program 2)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (prefix left right outLeft outRight : OTerm α),
    G B Γ (exchangeProjection false H Decl Bag) (suc z) ![left,right] →
    G B Γ sparsePrepend outLeft ![prefix,left] →
    G B Γ sparsePrepend outRight ![prefix,right] →
    G B Γ (exchangeProjection false H Decl Bag) (suc z) ![outLeft,outRight]

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleSparseListContextTargetsV1
