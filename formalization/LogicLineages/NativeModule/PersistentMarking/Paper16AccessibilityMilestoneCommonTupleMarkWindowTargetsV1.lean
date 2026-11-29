module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleNumberedStampTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedHeadTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralRankForwardRowsProof

/-! The actual Mark target window from its original ordinary source.
Existing finite type guards and the original closed source list supply
the declared result type; no target Q or extra lexical list is assumed. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleMarkWindowTargetsV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalCoverNumberedLayerTargets (numberedTerm)
open NumberedWindowInternalCoverSelectedGrammarOrdinaryOwnTargets (ordinaryKey)
open NumberedWindowInternalCoverNamedLeafMeasureTargets (namedMeasureBase)
open NumberedWindowInternalFreshProbeDispatchOriginalWindowTargets (sourceWindow)
open NumberedWindowInternalLiteralRankForwardRowsProof (OpenRankTypeGuards)
open NumberedWindowInternalLiteralStrictMeasuredMemoTransportProof (selectedBiAuxType)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (lexicalReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1 (typedTermPrograms typedArgsPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedHeadTargetsV1 (LexicalNumberedTypeReports)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftTargetsV1 (zeroShiftSyntax)
open Paper16AccessibilityMilestoneBetaTargetProgramLexicalCoherentFreshTargetsV3 (lexicalFreshWindow)
open Paper16AccessibilityMilestoneCarrierShapeTargetsV2 (HeaderedSyntaxLeaf)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureTargetsV1 (actualTermMeasure)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (DeclarationTypeFit)
open Paper16AccessibilityMilestoneStructuralStackCoherentWindowTargetsV3 (finiteTypeProgram)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)

def OpenLexicalArgsNilFromTerm : Prop :=
  ∀ (s : Settings) (F Decl DA R TV HV : Program 1) (B : Positive (Fin 1))
    (α : Type) (Γ : List (Formula α)) (ctx raw ty : OTerm α),
    D B Γ (lexicalReport (typedTermPrograms s F Decl DA R TV HV) ctx raw ty) →
    D B Γ (lexicalReport (typedArgsPrograms s F Decl DA R TV HV) ctx z z)

def OpenLexicalMarkedFromOrdinary : Prop :=
  ∀ (s : Settings) (F Decl DA R TV HV : Program 1) (B : Positive (Fin 1))
    (α : Type) (Γ : List (Formula α)) (ctx ty head args stamp : OTerm α),
    let P := typedTermPrograms s F Decl DA R TV HV
    LexicalNumberedTypeReports s TV B Γ ty →
    D B Γ (lexicalReport P ctx (ordinaryKey head args) ty) →
    D B Γ (unary Decl ty head) ∧ D B Γ (lexicalReport P ctx (numberedTerm head ty stamp args z) ty)

def OpenMarkWindow : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (F Decl DA R TV HV fallback : Program 1),
    let s := fixed S K
    let P := typedTermPrograms s F Decl DA R TV HV
    let V := zeroShiftSyntax P.syntaxGuard TV
    let Tg := selectedBiAuxType s (finiteTypeProgram s TV) TV
    let Q := lexicalFreshWindow s F Decl DA R TV HV (namedMeasureBase (actualTermMeasure fallback))
    DecisionSourceUniverse.Closed K → DeclarationTypeFit Decl → HeaderedSyntaxLeaf V →
    OpenRankTypeGuards (sourceWindow K) Tg TV →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx ty head args stamp : OTerm α),
      D B Γ (windowAt Q ctx ty (ordinaryKey head args)) →
      D B Γ (unary Decl ty head) ∧ D B Γ (windowAt Q ctx ty (numberedTerm head ty stamp args z))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleMarkWindowTargetsV1
