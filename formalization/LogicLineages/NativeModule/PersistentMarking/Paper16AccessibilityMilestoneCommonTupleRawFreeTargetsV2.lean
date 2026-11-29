module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleLexicalFitsTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildBoundSyntaxFrontOpenRowsTargetsV1

/-! Frozen 28 November 2026 (Fable F, local Fable continuation): layer 2a of the common final
tuple — everything on the tuple that does not read the raw program. Second form:
`CommonTupleRawFreeTargetsV1` is kept unchanged; here the probe inputs `placed` of the installed
window are chosen before the raw program and `A.probes = placed` is exported, so that the
constructor-guard extension of the raw program may contain `chosenH placed (sourceWindow K)`
(`fableG/TUPLE-REQUESTS.md`).

For a closed source universe ONE choice of the type guard `tv`, head-syntax program `HV`,
lexical callbacks `F Decl DA R`, measure fallback and original leaf family is made. Then, for
every calibrated exchange `X` (the exchange inside the joined base is not yet settled for the
final tuple) the lexical program expressions carry their calibrations, the raw-free open memo
laws, the measured fresh law, the headered-syntax law and the stored-type / no-ground-lambda
leaf laws of the coherent base; and for EVERY calibrated raw program there is an installed
window with the typed context guard, the finite address scalar, the filtered memo least and
that raw program, on which the four raw-free rows `CarrierShapeCases`, `GroundNotLambda`,
`GeneralSeedLeast`, `FreshSeedLeast` hold for every `c`.

The raw program is universally quantified because the final raw program is a constructor-guard
extension chosen by the constructor lane; every statement here is independent of it.

Not claimed: any `OpenRows` field; `JoinedAt`, `CarrierTypingCases`, `BoundStep`, `LambdaStep`
or any other statement that reads the raw program; the fresh-carrier row K1; any choice of `X`
or of the raw program. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleRawFreeTargetsV2

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowInternalFreshProbeDispatchOriginalWindowTargets (sourceWindow)
open NumberedWindowInternalLiteralCoveredMemo (coveredMemoWindow)
open NumberedWindowInternalSparseAddressPositiveCalibrationTargets (ActualTypeGuard)
open NumberedWindowInternalSparseTypedRawTargets (ActualPackedWindow ActualRawSyntax)
open NumberedWindowInternalSparsePathAdvanceTargets (ActualLeastCalibration ActualRawCalibration)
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
open NumberedWindowInternalSparseCanonicalAddressThinDefinitions (addressScalar)
open NumberedWindowInternalSparseApplicationFrontend (applicationCore applicationGuard)
open NumberedWindowInternalLiteralFiniteScalarGuardProof (finiteCodes finiteScalar)
open NumberedWindowInternalLiteralRootDispatchNumericProof (LeafFit)
open NumberedWindowInternalLiteralAuxRootLeaf (leafAtAuxiliary)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)
open NumberedWindowInternalFreshProbeParsedTyped (Inputs)
open Paper16AccessibilityMilestoneTypedRowsTargetsV2 (GroundNotLambda)
open Paper16AccessibilityMilestoneGeneralSeedLeastTargetsV2 (GeneralSeedLeast)
open Paper16AccessibilityMilestoneFreshApplicationTargetsV2 (FreshSeedLeast)
open Paper16AccessibilityMilestoneCarrierShapeTargetsV2 (HeaderedSyntaxLeaf CarrierShapeCases)
open Paper16AccessibilityMilestoneLambdaClipWindowTargetsV2 (NoGroundLambdaLeaf)
open Paper16AccessibilityMilestoneTypeFrontWindowTargetsV2 (StoredTypeLeaf)
open Paper16AccessibilityMilestoneStructuralStackTypedContextTargetsV1 (typedContextGuard)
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

/-- The raw-free part of the common tuple. -/
def RawFreeTuple : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty), DecisionSourceUniverse.Closed K →
    ∃ (tv HV F Decl DA R fallback : Program 1) (oldLeaf : Nat → Program 3),
      ActualTypeGuard tv ∧ HeadSyntaxFit HV ∧ DeclarationTypeFit Decl ∧
      AnnotationTypeFit (annType F Decl) ∧ TermMeasureCalibrated fallback ∧
      LeafFit
        (NumberedWindowRootDispatchAlgorithm.fixed S.entries (fixed S K).window.2)
        (leafAtAuxiliary oldLeaf) ∧
      ∀ (X : Program 2), ActualTermExchange (fixed S K) X →
        let s := fixed S K
        let Pl := typedTermPrograms s F Decl DA R tv HV
        let Tg := selectedBiAuxType s (finiteTypeProgram s tv) tv
        let base := coherentBase (lexicalFormer s F Decl DA R tv HV) (lexicalBase Pl)
        let V := zeroShiftSyntax Pl.syntaxGuard tv
        let Va := unitAuxSyntax V tv
        let baseM := namedMeasureBase (actualTermMeasure fallback)
        let C := measuredStrictCover V tv baseM
        let Q := joinedAuxiliaryWindow s base Tg V tv baseM
        let Base := joinedBiAuxBase s X base Tg V tv baseM
        let E := recursiveTypedMemo Base
        let L := memoFilteredLeast C Base s
        let U := matrixBetaAt Va (matrixShiftHit Va)
        ActualRawSyntax Va ∧ InstanceFit U ∧
        ActualPackedWindow s (coveredMemoWindow C s base Tg Va) ∧
        ActualPackedWindow s (strictSealedWindow C s base Tg) ∧
        ActualPackedWindow s Q ∧ ActualLeastCalibration s L ∧
        CanReverse Base ∧ WindowEndpoints Q E ∧ Preserves E (packedLeastOn C E s) ∧
        MemoSelectedReports C s Base ∧ OpenRankTypeGuards (sourceWindow K) Tg tv ∧
        FreshRawInstance Q U ∧
        HeaderedSyntaxLeaf V ∧ NoGroundLambdaLeaf base ∧
        StoredTypeLeaf 0 2 base ∧ StoredTypeLeaf 1 2 base ∧ StoredTypeLeaf 3 1 base ∧
        ∃ placed : Inputs,
        placed.applicationGuard =
          applicationGuard
            (finiteScalar (addressScalar (typedContextGuard tv) tv Q L)
              (finiteCodes (sourceWindow K))) L ∧
        ∀ raw : Program 5, ActualRawCalibration S.entries s raw →
          ∃ A : InstalledWindow S K (sourceWindow K),
            A.probes = placed ∧
            A.typeGuard = tv ∧
            A.contextGuard = typedContextGuard tv ∧
            A.raw = raw ∧
            A.least = L ∧
            A.scalar =
              finiteScalar (addressScalar (typedContextGuard tv) tv Q L)
                (finiteCodes (sourceWindow K)) ∧
            A.application = applicationCore L ∧
            A.probes.applicationGuard = applicationGuard A.scalar A.least ∧
            ∀ c : Nat,
              CarrierShapeCases A c Q ∧ GroundNotLambda A c ∧
              GeneralSeedLeast A c ∧ FreshSeedLeast A c

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleRawFreeTargetsV2
