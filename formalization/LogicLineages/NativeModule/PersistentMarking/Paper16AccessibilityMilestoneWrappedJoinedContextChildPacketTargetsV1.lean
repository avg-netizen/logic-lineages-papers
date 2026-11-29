module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextChildHopTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextChildTypingTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatSelectedTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatDirectFieldBoundsTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatChildAddressTargetsV1

/-! The actual typed contextual child has two selected addresses in one
original context. The direct path retains a genuine bounded raw child
witness on the same installed raw checker. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextChildPacketTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowArithmeticTyCode (encodeTy)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowComputabilityFormulaTargets (accepts)
open NumberedWindowInternalCoverNamedLeafMeasureTargets (namedMeasureBase)
open NumberedWindowInternalFreshProbeDispatchOriginalWindowTargets (sourceWindow)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralFiniteScalarGuardProof (finiteCodes finiteScalar)
open NumberedWindowInternalLiteralHopCarrier (rawWithTarget)
open NumberedWindowInternalLiteralLeastOnFixedPointProof (WindowEndpoints)
open NumberedWindowInternalLiteralPackedLeastOnProof (packedLeastOn)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralRoundObserverTargets (Preserves)
open NumberedWindowInternalLiteralStrictMeasuredMemoTransportProof (selectedBiAuxType)
open NumberedWindowInternalLiteralStrictMeasuredScratchProof (measuredStrictCover)
open NumberedWindowInternalLiteralTypedMemoLeastLawsProof (memoFilteredLeast MemoSelectedReports)
open NumberedWindowInternalLiteralTypedMemoUnfoldingProof (recursiveTypedMemo)
open NumberedWindowInternalLiteralTypeMembershipTargets (literalMembership)
open NumberedWindowInternalSparseAddressPositive (addressPositive)
open NumberedWindowInternalSparseAddressSingletonTargets (singletonCertificate)
open NumberedWindowInternalSparseCanonicalAddressThinDefinitions (addressScalar)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalCoherenceTargetsV1 (coherentBase)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1 (typedTermPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftTargetsV1 (zeroShiftSyntax)
open Paper16AccessibilityMilestoneBetaTargetProgramLexicalCoherentFreshTargetsV3 (lexicalFormer lexicalFreshWindow)
open Paper16AccessibilityMilestoneCarrierShapeTargetsV2 (HeaderedSyntaxLeaf)
open Paper16AccessibilityMilestoneCommonTupleStatDirectFieldBoundsTargetsV1 (addressCapTerm)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (childAddress)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureTargetsV1 (actualTermMeasure)
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (guardedChildLeast)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatFuelTargetsV1 (wrappedWitnessProgram statPathFuel)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatWitnessFuelTargetsV1 (statTypeCap)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (DeclarationTypeFit)
open Paper16AccessibilityMilestoneStructuralStackCoherentWindowTargetsV3 (lexicalBase finiteTypeProgram)

structure ContextChildPathReports (path G : Program 3) (types : List Nat)
    (B : Positive (Fin 1)) {α : Type} (Γ : List (Formula α))
    (ctx ty q w r src dst cap typeCap fuel : OTerm α) : Prop where
  sourceSlot : D B Γ (programGraph (childAddress G types) (addressTerm ctx ty src) ![ctx,q])
  targetSlot : D B Γ (programGraph (childAddress G types) (addressTerm ctx ty dst) ![ctx,r])
  sourceBound : D B Γ (ltF (addressTerm ctx ty src) (suc (addressCapTerm cap ctx typeCap)))
  targetBound : D B Γ (ltF (addressTerm ctx ty dst) (suc (addressCapTerm cap ctx typeCap)))
  positive : D B Γ (accepts path (addressTerm ctx ty src) (singletonCertificate dst q w r) (addressTerm ctx ty dst))
  certificateBound : D B Γ (ltF (singletonCertificate dst q w r) fuel)

def OpenContextChildPathPacket : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (F Decl DA R TV HV fallback cv : Program 1)
    (Base : Program 4) (raw : Program 5),
    let s := fixed S K
    let Pl := typedTermPrograms s F Decl DA R TV HV
    let Tg := selectedBiAuxType s (finiteTypeProgram s TV) TV
    let base := coherentBase (lexicalFormer s F Decl DA R TV HV) (lexicalBase Pl)
    let V := zeroShiftSyntax Pl.syntaxGuard TV
    let baseM := namedMeasureBase (actualTermMeasure fallback)
    let C := measuredStrictCover V TV baseM
    let Q := lexicalFreshWindow s F Decl DA R TV HV baseM
    let E := recursiveTypedMemo Base
    let L := memoFilteredLeast C Base s
    let finite := finiteCodes (sourceWindow K)
    let i := finiteScalar (addressScalar cv TV Q L) finite
    let G := guardedChildLeast Q L
    let path := addressPositive cv TV (rawWithTarget i cv TV raw L) L
    DeclarationTypeFit Decl → HeaderedSyntaxLeaf V →
    WindowEndpoints Q E → Preserves E (packedLeastOn C E s) → MemoSelectedReports C s Base →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
      (ctx ty q w r cap W fuel : OTerm α) (goal : Formula α),
    D B Γ (unary cv (suc z) ctx) → D B Γ (unary TV (suc z) ty) →
    D B Γ (literalMembership finite ty) → D B Γ (literalMembership (K.map encodeTy) ty) →
    D B Γ (windowAt Q ctx ty q) → D B Γ (windowAt Q ctx ty r) →
    D B Γ (programGraph raw (suc z) ![ctx,ty,q,w,r]) →
    D B Γ (ltF q cap) → D B Γ (ltF r cap) → D B Γ (ltF w (suc W)) →
    D B Γ (unary wrappedWitnessProgram W cap) → D B Γ (unary statPathFuel fuel cap) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (a b : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      ContextChildPathReports path G (K.map encodeTy) B Δ
        (ctx.relabel j) (ty.relabel j) (q.relabel j) (w.relabel j) (r.relabel j) a b
        (cap.relabel j) (numeral (statTypeCap K)) (fuel.relabel j) →
      D B Δ (goal.relabel j)) → D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextChildPacketTargetsV1
