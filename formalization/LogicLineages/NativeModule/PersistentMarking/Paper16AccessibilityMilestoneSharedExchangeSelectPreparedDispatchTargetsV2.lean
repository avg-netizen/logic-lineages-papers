module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectMappedLookupTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsSelectTapeTargetsV3
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePassWindowTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawRunRootTargets

/-! The arbitrary object witness transport uses named programs. The pointwise
image callback retains the exact old program and actual new window inputs. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectPreparedDispatchTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalRawListRecursionSyntaxProof (dropGraph lookupGraph)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowFieldAlgorithm (pack)

open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)

open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)

open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)

open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput)

open Paper16AccessibilityMilestoneConstructorRuleRowsSelectTapeTargetsV3 (selectRoutes)
open Paper16AccessibilityMilestoneSharedExchangeSelectMappedLookupTargetsV1 (SelectIndexedImage)
open Paper16AccessibilityMilestoneSharedExchangeSelectTapeProbesTargetsV1 (SelectTapeShape)
open Paper16AccessibilityMilestoneSharedExchangeTransparentSelectTargetsV2 (rawSelectFlag)

open Paper16AccessibilityMilestoneWrappedJoinedSelectPrefixTermsTargetsV1 (rawSelectPrefixTerm)
open SourceComputabilityFormulaSupportProof (numeral)

def SelectPreparedImageAt (K : List Ty) (Q : Program 3) (Wrapped : Program 5) (B : Positive (Fin 1)) : Prop :=
  ∀ (M : Program 3) (domains : List Ty) (τ : Ty) (α : Type) (Γ : List (Formula α))
    (arg depth ctx ty r f ann label bs es flag index types decoded suffix picked image : OTerm α) (extra : Bool),
    let q := labelOutput f ann (suc label) bs es
    let payload := rawCons (numeral 2) (packedBody [flag,index,types])
    (domains,τ) ∈ selectRoutes K →
    (if extra then (∃ n : OTerm α, D B Γ (eqn flag (suc n))) else D B Γ (eqn flag z)) →
    D B Γ (eqn ty (numeral (encodeTy τ))) →
    D B Γ (eqn ann (numeral (encodeTy τ))) →
    D B Γ (eqn types (numeral (pack (domains.map encodeTy)))) →
    D B Γ (eqn r (rawSelectPrefixTerm f label bs es τ image domains)) →
    D B Γ (bit rawSelectFlag ![q,payload,r]) →
    SelectIndexedImage M B Γ arg depth index (if extra then es else bs) picked decoded suffix image →
    D B Γ (windowAt Q ctx ty q) →
    D B Γ (windowAt Q ctx ty r) →
    D B Γ (programGraph Wrapped (suc z) ![ctx,ty,q,rootWitnessTerm payload,r])

def SelectPreparedDispatch (K : List Ty) (Q : Program 3) (Wrapped : Program 5) (B : Positive (Fin 1)) : Prop :=
  ∀ (M : Program 3) (domains : List Ty) (τ : Ty) (α : Type) (Γ : List (Formula α))
    (input depth targetCtx ty q payload r left right f ann label bs es flag index fieldTypes code picked tail : OTerm α)
    (extra : Bool),
    (domains,τ) ∈ selectRoutes K →
    SelectTapeShape B Γ q payload f ann label bs es flag index fieldTypes extra →
    D B Γ (eqn ty (numeral (encodeTy τ))) →
    D B Γ (eqn ann (numeral (encodeTy τ))) →
    D B Γ (eqn fieldTypes (numeral (pack (domains.map encodeTy)))) →
    D B Γ (eqn r (rawSelectPrefixTerm f label bs es τ picked domains)) →
    D B Γ (bit rawSelectFlag ![q,payload,r]) →
    D B Γ (parserGraph (suc code) (if extra then es else bs)) →
    D B Γ (dropGraph (suc tail) index code) →
    D B Γ (lookupGraph picked index code) →
    D B Γ (memberGraph code picked) →
    D B Γ (matrixColumnReport true M input depth q left) →
    D B Γ (matrixColumnReport true M input depth r right) →
    D B Γ (windowAt Q targetCtx ty left) → D B Γ (windowAt Q targetCtx ty right) →
    D B Γ (programGraph Wrapped (suc z) ![targetCtx,ty,left,rootWitnessTerm payload,right])

def OpenSelectPreparedDispatch : Prop :=
  ∀ K Q Wrapped B, SelectPreparedImageAt K Q Wrapped B → SelectPreparedDispatch K Q Wrapped B

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectPreparedDispatchTargetsV2
