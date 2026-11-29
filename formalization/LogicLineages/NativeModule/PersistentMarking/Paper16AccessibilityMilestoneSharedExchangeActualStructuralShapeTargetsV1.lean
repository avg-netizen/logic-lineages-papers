module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeJoinedStructuralShapeTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLexicalCoherentFreshTargetsV3
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasureTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedContextTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNamedLeafMeasureTargets

/-! Original structural shape on the unchanged lexical coherent tuple. -/
@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeActualStructuralShapeTargetsV1

open LogicLineages.OrdinalComparison.TerminationOrdering
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowInternalCoverNamedLeafMeasureTargets (namedMeasureBase)
open NumberedWindowInternalFreshProbeDispatchOriginalWindowTargets (sourceWindow)
open NumberedWindowInternalLiteralBiAuxBaseWindowLiftProof (joinedBiAuxBase)
open NumberedWindowInternalLiteralFiniteScalarGuardProof (finiteCodes finiteScalar)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open NumberedWindowInternalLiteralRankForwardRowsProof (OpenRankTypeGuards)
open NumberedWindowInternalLiteralStrictMeasuredMemoTransportProof (selectedBiAuxType)
open NumberedWindowInternalLiteralStrictMeasuredScratchProof (measuredStrictCover)
open NumberedWindowInternalLiteralTypedMemoLeastLawsProof (memoFilteredLeast MemoSelectedReports)
open NumberedWindowInternalSparseCanonicalAddressThinDefinitions (addressScalar)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalCoherenceTargetsV1 (coherentBase)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1 (typedTermPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftTargetsV1 (zeroShiftSyntax)
open Paper16AccessibilityMilestoneBetaTargetProgramLexicalCoherentFreshTargetsV3 (lexicalFormer)
open Paper16AccessibilityMilestoneBoundNeutralTargetsV2 (boundSource)
open Paper16AccessibilityMilestoneCarrierShapeTargetsV2 (CarrierShapeCases)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureTargetsV1 (actualTermMeasure)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (constructorHead)
open Paper16AccessibilityMilestoneRawDepthChildSelectionTargetsV2 (MemoTransportLaws)
open Paper16AccessibilityMilestoneRawDepthChildShapeTargetsV1 (StructuralShapeRow)
open Paper16AccessibilityMilestoneRawDepthTargetsV3 (rawDepth)
open Paper16AccessibilityMilestoneStructuralStackCoherentWindowTargetsV3 (lexicalBase finiteTypeProgram)
open Paper16AccessibilityMilestoneStructuralStackTypedContextTargetsV1 (typedContextGuard)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (StackPrograms)
open Paper16AccessibilityMilestoneTargetsV2 (CarrierTypingCases InstalledWindow)
open Paper16AccessibilityMilestoneTypedRowsTargetsV2 (GroundNotLambda)
open Paper16AccessibilityMilestoneTypeFrontWindowTargetsV2 (StoredTypeLeaf)

def ActualCoherentStructuralShape : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (A : InstalledWindow S K (sourceWindow K))
    (F Decl DA R TV HV fallback : Program 1) (X : Program 2),
    let s := fixed S K
    let Pl := typedTermPrograms s F Decl DA R TV HV
    let Tg := selectedBiAuxType s (finiteTypeProgram s TV) TV
    let base := coherentBase (lexicalFormer s F Decl DA R TV HV) (lexicalBase Pl)
    let V := zeroShiftSyntax Pl.syntaxGuard TV
    let baseM := namedMeasureBase (actualTermMeasure fallback)
    let C := measuredStrictCover V TV baseM
    let Q := joinedAuxiliaryWindow s base Tg V TV baseM
    let Base := joinedBiAuxBase s X base Tg V TV baseM
    let L := memoFilteredLeast C Base s
    A.typeGuard = TV → A.contextGuard = typedContextGuard TV → A.least = L →
    A.scalar = finiteScalar (addressScalar (typedContextGuard TV) TV Q L)
      (finiteCodes (sourceWindow K)) →
    MemoTransportLaws C s Q Base → MemoSelectedReports C s Base →
    OpenRankTypeGuards (sourceWindow K) Tg TV →
    StoredTypeLeaf 0 2 base → StoredTypeLeaf 1 2 base → StoredTypeLeaf 3 1 base →
    ∀ (c : Nat) (P : StackPrograms),
      P.depth = rawDepth → P.bound = boundSource → P.head = constructorHead →
      CarrierShapeCases A c Q → CarrierTypingCases A c → GroundNotLambda A c →
      StructuralShapeRow A c P

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeActualStructuralShapeTargetsV1
