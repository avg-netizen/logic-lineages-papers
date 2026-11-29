module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextChildPacketTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextBoundedWitnessTargetsV1

/-! Instantiate the child path packet at one original installed A after
the bounded replacement supplier opens a fresh accepted witness. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextActualChildTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open ID1Completion.SourcePresentation (sourceBody)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowArithmeticTyCode (encodeTy)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalCoverNamedLeafMeasureTargets (namedMeasureBase)
open NumberedWindowInternalFreshProbeDispatchOriginalWindowTargets (sourceWindow)
open NumberedWindowInternalLiteralFiniteScalarGuardProof (finiteScalar finiteCodes)
open NumberedWindowInternalLiteralLeastOnFixedPointProof (WindowEndpoints)
open NumberedWindowInternalLiteralPackedLeastOnProof (packedLeastOn)
open NumberedWindowInternalLiteralRankForwardRowsProof (OpenRankTypeGuards)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralRoundObserverTargets (Preserves)
open NumberedWindowInternalLiteralStrictMeasuredMemoTransportProof (selectedBiAuxType)
open NumberedWindowInternalLiteralStrictMeasuredScratchProof (measuredStrictCover)
open NumberedWindowInternalLiteralTypedMemoLeastLawsProof (memoFilteredLeast MemoSelectedReports)
open NumberedWindowInternalLiteralTypedMemoUnfoldingProof (recursiveTypedMemo)
open NumberedWindowInternalSparseCanonicalAddressThinDefinitions (addressScalar)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1 (typedTermPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftTargetsV1 (zeroShiftSyntax)
open Paper16AccessibilityMilestoneBetaTargetProgramLexicalCoherentFreshTargetsV3 (lexicalFreshWindow)
open Paper16AccessibilityMilestoneCarrierShapeTargetsV2 (HeaderedSyntaxLeaf)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureTargetsV1 (actualTermMeasure)
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (guardedChildLeast)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatFuelTargetsV1 (wrappedWitnessProgram statPathFuel)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatWitnessFuelTargetsV1 (statTypeCap)
open Paper16AccessibilityMilestoneSharedExchangeContextBoundedWitnessTargetsV1 (BoundedContextWitnessAt)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (DeclarationTypeFit)
open Paper16AccessibilityMilestoneStructuralStackCoherentWindowTargetsV3 (finiteTypeProgram)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)
open Paper16AccessibilityMilestoneWrappedJoinedContextChildPacketTargetsV1 (ContextChildPathReports)

def OpenActualContextChildPath : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (F Decl DA R TV HV fallback : Program 1)
    (Base : Program 4) (A : InstalledWindow S K (sourceWindow K)) (c : Nat),
    let s := fixed S K
    let Pl := typedTermPrograms s F Decl DA R TV HV
    let Tg := selectedBiAuxType s (finiteTypeProgram s TV) TV
    let V := zeroShiftSyntax Pl.syntaxGuard TV
    let baseM := namedMeasureBase (actualTermMeasure fallback)
    let C := measuredStrictCover V TV baseM
    let Q := lexicalFreshWindow s F Decl DA R TV HV baseM
    let E := recursiveTypedMemo Base
    let L := memoFilteredLeast C Base s
    let G := guardedChildLeast Q L
    let B := sourceBody A.presentation c
    A.least = L → A.typeGuard = TV →
    A.scalar = finiteScalar (addressScalar A.contextGuard TV Q L) (finiteCodes (sourceWindow K)) →
    DeclarationTypeFit Decl → HeaderedSyntaxLeaf V → OpenRankTypeGuards (sourceWindow K) Tg TV →
    WindowEndpoints Q E → Preserves E (packedLeastOn C E s) → MemoSelectedReports C s Base →
    BoundedContextWitnessAt A c Q →
    ∀ (α : Type) (Γ : List (Formula α)) (ctx ty q incoming r cap W fuel : OTerm α) (goal : Formula α),
    D B Γ (unary A.contextGuard (suc z) ctx) →
    D B Γ (windowAt Q ctx ty q) → D B Γ (windowAt Q ctx ty r) →
    D B Γ (programGraph A.raw (suc z) ![ctx,ty,q,incoming,r]) →
    D B Γ (ltF q cap) → D B Γ (ltF r cap) →
    D B Γ (unary wrappedWitnessProgram W cap) → D B Γ (unary statPathFuel fuel cap) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (fresh a b : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      ContextChildPathReports A.path G (K.map encodeTy) B Δ
        (ctx.relabel j) (ty.relabel j) (q.relabel j) fresh (r.relabel j) a b
        (cap.relabel j) (numeral (statTypeCap K)) (fuel.relabel j) →
      D B Δ (goal.relabel j)) → D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextActualChildTargetsV1
