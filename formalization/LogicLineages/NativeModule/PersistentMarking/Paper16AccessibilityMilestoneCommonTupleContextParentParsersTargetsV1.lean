module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleActualConstructorArgsParserTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawInstallationTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralJoinedRawFunctionLiftProof
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorSlotTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextArgsParserTargetsV1

/-! Real chosen constructor windows pay the positive parser of the
original focused argument list, independently of numeric calibration. -/
@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextParentParsersTargetsV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowInternalCoverNamedLeafMeasureTargets (namedMeasureBase)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1 (typedTermPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftTargetsV1 (zeroShiftSyntax)
open Paper16AccessibilityMilestoneBetaTargetProgramLexicalCoherentFreshTargetsV3 (lexicalFreshWindow)
open Paper16AccessibilityMilestoneCarrierShapeTargetsV2 (HeaderedSyntaxLeaf)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureTargetsV1 (actualTermMeasure)
open Paper16AccessibilityMilestoneCommonTupleConstructorSlotTargetsV1 (slotParent)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextArgsParserTargetsV1 (parserPresent)

open ID1Completion.InternalControlGraph (programGraph)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalLiteralStrictMeasuredMemoTransportProof (selectedBiAuxType)
open NumberedWindowInternalLiteralNormalizedAuxSyntaxProof (unitAuxSyntax)
open NumberedWindowInternalLiteralStrictMeasuredScratchProof (measuredStrictCover)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalCoherenceTargetsV1 (coherentBase)
open Paper16AccessibilityMilestoneBetaTargetProgramLexicalCoherentFreshTargetsV3 (lexicalFormer)
open Paper16AccessibilityMilestoneStructuralStackCoherentWindowTargetsV3 (lexicalBase finiteTypeProgram)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (annType)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawInstallationTargetsV1 (typedStrictDualRaw)
def OpenActualContextParentParsers : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (F Decl DA R TV HV fallback : Program 1),
    let s := fixed S K
    let Pl := typedTermPrograms s F Decl DA R TV HV
    let Tg := selectedBiAuxType s (finiteTypeProgram s TV) TV
    let base := coherentBase (lexicalFormer s F Decl DA R TV HV) (lexicalBase Pl)
    let V := zeroShiftSyntax Pl.syntaxGuard TV
    let Va := unitAuxSyntax V TV
    let baseM := namedMeasureBase (actualTermMeasure fallback)
    let C := measuredStrictCover V TV baseM
    let Q := joinedAuxiliaryWindow s base Tg V TV baseM
    ∀ (leaf : Nat → Program 3),
    let Ann := annType F Decl
    let old := typedStrictDualRaw C s leaf Ann base base Tg Va Tg
    HeaderedSyntaxLeaf V →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (numbered extra : Bool)
      (ctx ty q w r head written stamp fixed left right : OTerm α) (goal : Formula α),
    D B Γ (programGraph old (suc z) ![ctx,ty,q,w,r]) →
    D B Γ (eqn q (slotParent numbered extra head written stamp fixed left)) →
    D B Γ (eqn r (slotParent numbered extra head written stamp fixed right)) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (ls rs : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (windowAt Q (ctx.relabel j) (ty.relabel j)
        (slotParent numbered extra (head.relabel j) (written.relabel j) (stamp.relabel j)
          (fixed.relabel j) (left.relabel j))) →
      D B Δ (windowAt Q (ctx.relabel j) (ty.relabel j)
        (slotParent numbered extra (head.relabel j) (written.relabel j) (stamp.relabel j)
          (fixed.relabel j) (right.relabel j))) →
      D B Δ (parserGraph (suc ls) (left.relabel j)) →
      D B Δ (parserGraph (suc rs) (right.relabel j)) → D B Δ (goal.relabel j)) → D B Γ goal
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextParentParsersTargetsV1
