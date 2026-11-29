module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleLambdaWindowTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeWrappedLambdaBodyStepTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeRootMatrixPathDispatchTargetsV2
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralDescendingTickSupportProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementDefinitions

/-! Same-binder physical lambda child and strict-mode free argument at the
actual source address, for the original variable-instance simulation. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStrictLambdaChildTargetsV3

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalCoverNamedLeafMeasureTargets (namedMeasureBase)
open NumberedWindowInternalLiteralAtomicTickNumericProof (atomicRoot)
open NumberedWindowInternalLiteralAuxRootLeaf (leafAtAuxiliary)
open NumberedWindowInternalLiteralJoinedRawFunctionLiftProof (selectedJoinedRaw)
open NumberedWindowInternalLiteralLambdaContextOwnRunProof (fullLambdaFallback)
open NumberedWindowInternalLiteralLambdaFrameOpenPartsProof (LambdaParts)
open NumberedWindowInternalLiteralLambdaFrameProof (lambdaFallback)
open NumberedWindowInternalAtomicRefinementDefinitions (freeSource)
open NumberedWindowInternalLiteralRootDispatchNumericProof (root)
open NumberedWindowInternalLiteralRootDispatchOpenProof (bit D)
open NumberedWindowInternalLiteralStrictMeasuredMemoTransportProof (selectedBiAuxType)
open NumberedWindowInternalNeutralFactsTargets (atom)
open NumberedWindowInternalSparseAddressPositiveOpenTargets (addressReport)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons suc z)
open NumberedWindowInternalSparseRawRun (ownRun)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalCoherenceTargetsV1 (coherentBase)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1 (typedTermPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftTargetsV1 (zeroShiftSyntax)
open Paper16AccessibilityMilestoneBetaTargetProgramLexicalCoherentFreshTargetsV3 (lexicalFormer lexicalFreshWindow)
open Paper16AccessibilityMilestoneCarrierShapeTargetsV2 (HeaderedSyntaxLeaf)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureTargetsV1 (actualTermMeasure)
open Paper16AccessibilityMilestoneSharedExchangeRootMatrixDispatchTargetsV1 (RootMatrixMode)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (DeclarationTypeFit)
open Paper16AccessibilityMilestoneStructuralStackCoherentWindowTargetsV3 (lexicalBase finiteTypeProgram)

def OpenStrictFreeArgument : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (u ctx ty arg : OTerm α) (goal : Formula α),
    D B Γ (atom freeSource u) → D B Γ (addressReport u ctx ty arg) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      RootMatrixMode B Δ (arg.relabel j) true →
      D B Δ (goal.relabel j)) →
    D B Γ goal

def OpenStrictLambdaChild : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (F Decl DA R TV HV fallback : Program 1)
    (leaf : Nat → Program 3) (other : Program 3),
    let s := fixed S K
    let Pl := typedTermPrograms s F Decl DA R TV HV
    let Tg := selectedBiAuxType s (finiteTypeProgram s TV) TV
    let base := coherentBase (lexicalFormer s F Decl DA R TV HV) (lexicalBase Pl)
    let V := zeroShiftSyntax Pl.syntaxGuard TV
    let baseM := namedMeasureBase (actualTermMeasure fallback)
    let Q := lexicalFreshWindow s F Decl DA R TV HV baseM
    let old := selectedJoinedRaw s base Tg V TV baseM leaf (lambdaFallback other)
    let P := atomicRoot (root (leafAtAuxiliary leaf))
    DeclarationTypeFit Decl → HeaderedSyntaxLeaf V →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
      (ctx dom cod q w r d a inner e b : OTerm α),
      LambdaParts B Γ q w r d a inner e b →
      D B Γ (windowAt Q ctx (rawCons dom cod) q) →
      D B Γ (windowAt Q ctx (rawCons dom cod) r) →
      D B Γ (bit (ownRun P (fullLambdaFallback other)) ![a,inner,b]) →
      D B Γ (eqn q (lambdaTerm dom a)) ∧
      D B Γ (eqn r (lambdaTerm dom b)) ∧
      D B Γ (ltF inner w) ∧
      D B Γ (windowAt Q (rawCons dom ctx) cod a) ∧
      D B Γ (windowAt Q (rawCons dom ctx) cod b) ∧
      D B Γ (programGraph old (suc z) ![rawCons dom ctx,cod,a,inner,b])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStrictLambdaChildTargetsV3
