module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeMatrixScratchEntryTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipTargets
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsDefinitions

/-! Every actual occurrence in a dense matrix image has an original
occurrence and a genuine corresponding entry in the same source body. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeScratchMapPreimageTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalClosedPrograms (allBlock)
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixScratchParserTargetsV2 (matrixScratchEntry)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapTargetsV1 (scratchMap)
open SourceComputabilityFormulaSupportProof (existsOne)

def scratchMapPreimageData {α : Type} (F : Program 3) (arg depth source image picked : OTerm α) : Formula α :=
  memberGraph source picked ⊓ programGraph F image ![arg,depth,picked]

def scratchMapPreimageBody {α : Type} (F : Program 3) (arg depth source image : OTerm α) :
    Formula (α ⊕ Fin 1) :=
  scratchMapPreimageData F (arg.relabel Sum.inl) (depth.relabel Sum.inl) (source.relabel Sum.inl)
    (image.relabel Sum.inl) (.var (.inr 0))

def scratchMapHasPreimage {α : Type} (F : Program 3) (arg depth source image : OTerm α) : Formula α :=
  existsOne (scratchMapPreimageBody F arg depth source image)

def scratchMapPreimageFacts {α : Type} (F : Program 3) (arg depth source mapped image : OTerm α) : Formula α :=
  programGraph (scratchMap F) mapped ![source,arg,depth] ⊓ memberGraph mapped image

def scratchMapPreimageClause {α : Type} (F : Program 3) (arg depth source mapped image : OTerm α) : Formula α :=
  (scratchMapPreimageFacts F arg depth source mapped image).imp
    (scratchMapHasPreimage F arg depth source image)

def scratchMapPreimageMatrix {α : Type} (F : Program 3) (arg depth source : OTerm α) : Formula (α ⊕ Fin 2) :=
  scratchMapPreimageClause F (arg.relabel Sum.inl) (depth.relabel Sum.inl) (source.relabel Sum.inl)
    (.var (.inr 0)) (.var (.inr 1))

def scratchMapPreimageRow {α : Type} (F : Program 3) (arg depth source : OTerm α) : Formula α :=
  allBlock (scratchMapPreimageMatrix F arg depth source)

def OpenScratchMapMemberPreimage : Prop :=
  ∀ (F : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (arg depth source mapped image : OTerm α) (goal : Formula α),
    D B Γ (programGraph (scratchMap F) mapped ![source,arg,depth]) →
    D B Γ (memberGraph mapped image) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (picked : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      D B Δ (memberGraph (source.relabel j) picked) →
      D B Δ (programGraph F (image.relabel j) ![arg.relabel j,depth.relabel j,picked]) →
      D B Δ (goal.relabel j)) → D B Γ goal

def OpenMatrixScratchMemberPreimage : Prop :=
  ∀ (M : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (arg depth source mapped image : OTerm α) (goal : Formula α),
    D B Γ (programGraph (scratchMap (matrixScratchEntry M)) mapped ![source,arg,depth]) →
    D B Γ (memberGraph mapped image) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (picked : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      D B Δ (memberGraph (source.relabel j) picked) →
      D B Δ (matrixColumnReport true M (arg.relabel j) (depth.relabel j) picked (image.relabel j)) →
      D B Δ (goal.relabel j)) → D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeScratchMapPreimageTargetsV1
