module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramFreeWindowTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildFiniteTypeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneVariableFrontWindowOpenProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneVariableFrontSyntaxOpenProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneNamedLeafMemoProofV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralCoveredMemoRowSupportProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSealedWindowProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNamedLeafIntrinsicShapeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverInstallNonAuxWindowProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseDecodeSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramFreeWindowProofV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue programRename)
open ID1Completion.InternalTagArithmeticSyntaxProof (sucRelabel zRelabel)
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalAcceptanceBranchProof (successorBranchIntro)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionAccept)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalLessThanSupportProof (oneConstantValue)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename rawConsRename)
open NumberedWindowInternalSparseDecodeSyntaxProof (unaryInputsRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalSparseCoverScratch (scratchVertices)
open NumberedWindowInternalSparsePackedLeast (contextOption poolAtSeed)
open NumberedWindowInternalSparseScratchMembership (scratchMember)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof (graphRename)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalCoverNamedLeafMeasureTargets (namedPrior namedMeasureBase)
open NumberedWindowInternalFactoredAuxOwnCoverTargets (typesTerm)
open NumberedWindowInternalLiteralCoveredMemo (contextPresent ownSeed coveredMemoWindow)
open NumberedWindowInternalLiteralCoveredMemoRowSupportProof (coverageReport)
open NumberedWindowInternalLiteralNormalizedAuxSyntaxProof (unitAuxSyntax)
open NumberedWindowInternalLiteralStrictMeasuredScratchProof (measuredStrictCover)
open NumberedWindowInternalStrictAuxWindowTargets (strictAuxWindow)
open NumberedWindowInternalLiteralSealedWindowProof (exact_OpenSealedWindow)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (exact_OpenJoinedAuxiliaryWindow)
open NumberedWindowInternalCoverNamedLeafIntrinsicShapeProof (exact_OpenCoverNamedLeafIntrinsicShape)
open NumberedWindowInternalCoverInstallNonAuxWindowProof (exact_OpenCoverInstallNonAuxWindow)
open NumberedWindowInternalSparseRawFunctionFrame (termShape)
open Paper16AccessibilityMilestoneVariableFrontWindowTargetsV2 (variableFrontWindow)
open Paper16AccessibilityMilestoneVariableFrontWindowOpenProofV2 (exact_OpenVariableFrontWindow)
open Paper16AccessibilityMilestoneVariableFrontSyntaxOpenProofV2 (exact_OpenVariableFrontSyntax)
open Paper16AccessibilityMilestoneNamedLeafMemoProofV2
  (exact_NamedLeafUnitSyntax exact_NamedLeafOwnCover exact_NonAuxCoveredWindow)
open Paper16AccessibilityMilestoneRawDepthChildFiniteTypeProofV1 (exact_OpenFiniteResultBase)
open Paper16AccessibilityMilestoneBetaTargetProgramFreeWindowTargetsV2

attribute [local irreducible] programGraph

variable {body : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem namedRename {β : Type} (tag : Nat) (ty i : OTerm α) (j : α → β) :
    (namedTerm tag ty i).relabel j = namedTerm tag (ty.relabel j) (i.relabel j) := by
  simp only [namedTerm,rawConsRename,numeralRename,zRelabel]

private theorem ownSeedAtLeaf (V TV M : Program 1) (s : Settings) (ctx ty i : OTerm α)
    (member : Nonempty (Derivation body Γ (memberGraph (typesTerm s α) ty)))
    (valid : Nonempty (Derivation body Γ (unary (unitAuxSyntax V TV) (suc z) (namedTerm 0 ty i)))) :
    Nonempty (Derivation body Γ (programGraph
      (ownSeed (measuredStrictCover V TV (namedMeasureBase M)) s) (suc z)
      ![ctx, z, namedTerm 0 ty i])) := by
  let C := measuredStrictCover V TV (namedMeasureBase M)
  apply programCases (scratchVertices C s) ![namedTerm 0 ty i] _
  intro β j Δ vertices keep pool
  simp only [unaryInputsRename, namedRename] at pool
  simp only [programRename, tripleInputsRename, sucRelabel, zRelabel, namedRename]
  have member' := renameInto member j Δ keep
  simp only [graphRename, typesTerm, numeralRename] at member'
  have valid' := renameInto valid j Δ keep
  simp only [unaryRename, sucRelabel, zRelabel, namedRename] at valid'
  let leaf : OTerm β := namedTerm 0 (ty.relabel j) (i.relabel j)
  let xs : Fin 3 → OTerm β := ![ctx.relabel j, z, leaf]
  have pool' : Nonempty (Derivation body Δ (unary (scratchVertices C s) vertices leaf)) := pool
  have hit := exact_NamedLeafOwnCover V TV M s body β Δ (ty.relabel j) (i.relabel j) vertices
    member' valid' pool'
  apply compositionValue scratchMember ![poolAtSeed C s, .projection 2] (suc z) xs
    ![vertices, leaf] hit
  intro k
  refine Fin.cases ?_ (fun l => ?_) k
  · apply compositionValue (scratchVertices C s) (fun _ : Fin 1 => (.projection 2 : Program 3))
      vertices xs ![leaf] pool'
    intro l
    obtain rfl := Fin.eq_zero l
    exact projectionValue (2 : Fin 3) xs
  · obtain rfl := Fin.eq_zero l
    exact projectionValue (2 : Fin 3) xs

theorem exact_FreeWindowAtParsedContext : FreeWindowAtParsedContext := by
  intro s seed T TV seedV seedM B α Γ ctx ty i parsed V M base read typed checked typeMember
  let leaf := namedTerm 0 ty i
  let prior := namedPrior false ty i
  let C := measuredStrictCover V TV M
  let tape : Fin 3 → OTerm α := ![ctx,z,leaf]
  have contextValue : D B Γ (programGraph contextOption (suc parsed) tape) := by
    apply compositionValue parser (fun _ : Fin 1 => (.projection 0 : Program 3))
      (suc parsed) tape ![ctx] read
    intro k
    obtain rfl := Fin.eq_zero k
    exact projectionValue 0 tape
  have present : D B Γ (programGraph contextPresent (suc z) tape) :=
    successorBranchIntro contextOption (constantZero 3) (constantOne 3) (suc z) parsed tape
      contextValue (oneConstantValue tape)
  have checkedTerm : D B Γ (unary V (suc z) leaf) :=
    exact_OpenVariableFrontSyntax TV seedV B α Γ ty i (suc z) checked
  have valid := exact_NamedLeafUnitSyntax V TV B α Γ ty i checkedTerm
  have own : D B Γ (programGraph (ownSeed C s) (suc z) tape) :=
    ownSeedAtLeaf V TV seedM s ctx ty i typeMember valid
  have cover : D B Γ (coverageReport C s ctx leaf) :=
    conjunctionAccept contextPresent (ownSeed C s) tape present own
  have shape : D B Γ (unary termShape z leaf) :=
    (exact_OpenCoverNamedLeafIntrinsicShape false B α Γ ty i).1
  have windowBase := exact_OpenVariableFrontWindow T seed B α Γ ctx ty i parsed read typed
  have leafReport : D B Γ (programGraph base (suc ty) ![ctx,leaf]) :=
    (exact_OpenFiniteResultBase s (variableFrontWindow T seed) B α Γ ctx leaf ty).mpr
      ⟨windowBase,typeMember⟩
  have strict := exact_OpenCoverInstallNonAuxWindow base T B α Γ ctx prior ty shape leafReport
  have sealed := (exact_OpenSealedWindow C s (strictAuxWindow base T) ctx ty leaf).2 strict cover
  have memo := exact_NonAuxCoveredWindow C s base T (unitAuxSyntax V TV) B α Γ
    ctx prior ty shape leafReport valid cover
  exact (exact_OpenJoinedAuxiliaryWindow s base T V TV M ctx ty leaf).mpr ⟨sealed,memo⟩

#print axioms exact_FreeWindowAtParsedContext

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramFreeWindowProofV2
