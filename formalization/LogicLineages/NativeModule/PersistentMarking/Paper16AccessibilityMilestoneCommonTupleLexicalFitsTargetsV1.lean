module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleInstallTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLexicalMeasuredSelectionTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasureTargetsV1

/-! Frozen 28 November 2026 (Fable F, local Fable continuation): layer 1 of the common final
tuple. At the fixed settings of a closed source universe, for every calibrated type guard `TV`,
head-syntax program `HV`, measure fallback and term exchange `X`, ONE choice of the lexical
callbacks `F Decl DA R` carries, on the same program expressions,

* the numerical calibrations that the installation layer
  (`CommonTupleInstallTargetsV1.TypedContextInstallation`) asks of the window and least programs,
  and the two packed-window calibrations asked by the strict dual raw checker;
* the open memo laws of the joined base (reversal, endpoints, least preservation, selected
  reports, rank type guards), for the same `X`;
* the measured fresh law `FreshRawInstance Q U` of the lexical window and the matrix instance.

The exchange `X` inside the joined base is a parameter here on purpose: the choice between the
lambda/bound exchange front and the structural exchange program is not yet settled for the
final tuple (see `fableF/COMMON-TUPLE-INTERFACE.md`, open point B).

Not claimed: any `OpenRows` field, any installed window, any raw program calibration, any
choice of `X`. The numerical calibrations listed here are consumed only by the installation
layer; none is used as an open-term law. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleLexicalFitsTargetsV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowInternalFreshProbeDispatchOriginalWindowTargets (sourceWindow)
open NumberedWindowInternalLiteralCoveredMemo (coveredMemoWindow)
open NumberedWindowInternalSparseAddressPositiveCalibrationTargets (ActualTypeGuard)
open NumberedWindowInternalSparseTypedRawTargets (ActualPackedWindow ActualRawSyntax)
open NumberedWindowInternalSparsePathAdvanceTargets (ActualLeastCalibration)
open NumberedWindowInternalSparseScalarEdgeTargets (ActualTermExchange)
open NumberedWindowInternalFactoredCoverTargets (TermMeasureCalibrated)
open NumberedWindowInternalCoverNamedLeafMeasureTargets (namedMeasureBase)
open NumberedWindowInternalLiteralNormalizedAuxSyntaxProof (unitAuxSyntax)
open NumberedWindowInternalLiteralStrictMeasuredMemoTransportProof (selectedBiAuxType)
open NumberedWindowInternalLiteralStrictMeasuredScratchProof (measuredStrictCover)
open NumberedWindowInternalLiteralStrictSealedWindowProof (strictSealedWindow)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open NumberedWindowInternalLiteralBiAuxBaseWindowLiftProof (joinedBiAuxBase)
open NumberedWindowInternalLiteralTypedMemoUnfoldingProof (recursiveTypedMemo)
open NumberedWindowInternalLiteralPackedLeastOnProof (packedLeastOn)
open NumberedWindowInternalLiteralTypedMemoLeastLawsProof (memoFilteredLeast MemoSelectedReports)
open NumberedWindowInternalLiteralLeastOnFixedPointProof (WindowEndpoints)
open NumberedWindowInternalLiteralRoundObserverTargets (Preserves)
open NumberedWindowInternalLiteralRankForwardRowsProof (OpenRankTypeGuards)
open NumberedWindowInternalLiteralEnrichedEdgeReversalProof (CanReverse)
open NumberedWindowInternalLiteralBetaLeafProof (InstanceFit)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (DeclarationTypeFit AnnotationTypeFit annType)
open Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3 (HeadSyntaxFit)
open Paper16AccessibilityMilestoneStructuralStackCoherentWindowTargetsV3 (lexicalBase finiteTypeProgram)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureTargetsV1 (actualTermMeasure)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalCoherenceTargetsV1 (coherentBase)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1 (typedTermPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftTargetsV1 (zeroShiftSyntax)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftHit)
open Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixTargetsV1 (matrixBetaAt)
open Paper16AccessibilityMilestoneBetaTargetProgramLexicalCoherentFreshTargetsV3 (lexicalFormer)
open Paper16AccessibilityMilestoneBetaTargetProgramFreshAssemblyTargetsV2 (FreshRawInstance)

/-- The lexical program expressions of the common tuple, with every calibration and open memo
law that does not read the raw program. -/
def LexicalFits : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty), DecisionSourceUniverse.Closed K →
  ∀ (TV HV : Program 1), ActualTypeGuard TV → HeadSyntaxFit HV →
    ∃ F Decl DA R : Program 1,
      DeclarationTypeFit Decl ∧ AnnotationTypeFit (annType F Decl) ∧
      ∀ (fallback : Program 1) (X : Program 2),
        TermMeasureCalibrated fallback → ActualTermExchange (fixed S K) X →
        let s := fixed S K
        let Pl := typedTermPrograms s F Decl DA R TV HV
        let Tg := selectedBiAuxType s (finiteTypeProgram s TV) TV
        let base := coherentBase (lexicalFormer s F Decl DA R TV HV) (lexicalBase Pl)
        let V := zeroShiftSyntax Pl.syntaxGuard TV
        let Va := unitAuxSyntax V TV
        let baseM := namedMeasureBase (actualTermMeasure fallback)
        let C := measuredStrictCover V TV baseM
        let Q := joinedAuxiliaryWindow s base Tg V TV baseM
        let Base := joinedBiAuxBase s X base Tg V TV baseM
        let E := recursiveTypedMemo Base
        let L := memoFilteredLeast C Base s
        let U := matrixBetaAt Va (matrixShiftHit Va)
        ActualRawSyntax Va ∧ InstanceFit U ∧
        ActualPackedWindow s Q ∧ ActualLeastCalibration s L ∧
        ActualPackedWindow s (coveredMemoWindow C s base Tg Va) ∧
        ActualPackedWindow s (strictSealedWindow C s base Tg) ∧
        CanReverse Base ∧ WindowEndpoints Q E ∧ Preserves E (packedLeastOn C E s) ∧
        MemoSelectedReports C s Base ∧ OpenRankTypeGuards (sourceWindow K) Tg TV ∧
        FreshRawInstance Q U

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleLexicalFitsTargetsV1
