module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeIndexedScratchMapTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixScratchParserTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectPrefixTermsTargetsV1

/-! Replay the ordered original Select index and application spine on
the genuine two-column matrix and the original physical parsed lists. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectMatrixImagesTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalRawListRecursionSyntaxProof (dropGraph lookupGraph)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneWrappedJoinedSelectPrefixTermsTargetsV1 (rawSelectPrefixTerm)

def OpenIndexedMatrixChoice : Prop :=
  ∀ (M : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (arg depth index source mapped decoded decodedImage tail target picked image : OTerm α),
    D B Γ (matrixColumnReport false M arg depth source mapped) →
    D B Γ (parserGraph (suc decoded) source) →
    D B Γ (parserGraph (suc decodedImage) mapped) →
    D B Γ (dropGraph (suc tail) index decoded) →
    D B Γ (dropGraph target index decodedImage) →
    D B Γ (lookupGraph picked index decoded) →
    D B Γ (lookupGraph image index decodedImage) →
    D B Γ (memberGraph decoded picked) →
    D B Γ (matrixColumnReport true M arg depth picked image ⊓
      ((eqn target z).not ⊓ memberGraph decodedImage image))

def OpenMatrixSelectPrefix : Prop :=
  ∀ (M : Program 3) (domains : List Ty) (τ : Ty) (B : Positive (Fin 1))
    (α : Type) (Γ : List (Formula α))
    (arg depth f k bs es mappedBs mappedEs picked image : OTerm α),
    D B Γ (matrixColumnReport false M arg depth bs mappedBs) →
    D B Γ (matrixColumnReport false M arg depth es mappedEs) →
    D B Γ (matrixColumnReport true M arg depth picked image) →
    D B Γ (matrixColumnReport true M arg depth
      (rawSelectPrefixTerm f k bs es τ picked domains) (rawSelectPrefixTerm f k mappedBs mappedEs τ image domains))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectMatrixImagesTargetsV1
