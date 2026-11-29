module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeParallelReadTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeAnnotationTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneMemoStructuralRefinementTargetsV1

/-! Parallel raw exchanges preserve original intrinsic annotation.
This permits an independently reported numbered extra slot to enter
the same typed fiber as its corresponding slot. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeParallelAnnotationTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn z suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralNormalizedAuxSyntaxProof (unitAuxSyntax)
open NumberedWindowInternalSparseDirectedSeen (acceptEdge)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1 (typedTermPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftTargetsV1 (zeroShiftSyntax)
open Paper16AccessibilityMilestoneBetaTargetProgramLexicalCoherentFreshTargetsV3 (lexicalFreshWindow)
open Paper16AccessibilityMilestoneCarrierShapeTargetsV2 (HeaderedSyntaxLeaf)
open Paper16AccessibilityMilestoneSharedExchangeCalibrationTargetsV1 (lexicalExchangePrograms)
open Paper16AccessibilityMilestoneSharedExchangeHeterogeneousMatrixTargetsV1 (imageRelation)
open Paper16AccessibilityMilestoneSharedExchangeParallelRelationTargetsV2 (parallelRelation)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (annType)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeInductionTargetsV1
  (ExchangeImagePrograms imageSyntax imageExchange)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)

def annotationSide {n : Nat} (Ann : Program 1) (i : Fin n) : Program n :=
  .composition Ann (fun _ : Fin 1 => .projection i)

def comparedAnnotation (Ann : Program 1) : Program 2 :=
  .composition equalityTest ![annotationSide Ann 0,annotationSide Ann 1]

def guardedParallelTerm (P : ExchangeImagePrograms) : Program 4 :=
  let V := imageSyntax P true
  conjunction (annotationSide V 2) (conjunction (annotationSide V 3)
    (.composition (parallelRelation (imageExchange P true) true) ![.projection 2,.projection 3]))

def OpenParallelAnnotationComparison : Prop :=
  ∀ (Ann : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (a b ty ty' : OTerm α),
    G B Γ Ann ty ![a] → G B Γ Ann ty' ![b] →
    (G B Γ (comparedAnnotation Ann) (suc z) ![a,b] ↔ D B Γ (eqn ty ty'))

def OpenGuardedParallelTerm : Prop :=
  ∀ (P : ExchangeImagePrograms) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx ty a b : OTerm α),
    D B Γ (acceptEdge (guardedParallelTerm P) ctx ty a b) ↔
      D B Γ (unary (imageSyntax P true) (suc z) a) ∧ D B Γ (unary (imageSyntax P true) (suc z) b) ∧
      D B Γ (imageRelation (parallelRelation (imageExchange P true)) true a b)

def OpenParallelAnnotation : Prop :=
  ∀ (s : Settings) (F Decl TV HV : Program 1) (bound : Program 3),
    let P := lexicalExchangePrograms s F Decl TV HV bound
    let Ann := annType F Decl
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (a b ty ty' : OTerm α),
      D B Γ (unary (imageSyntax P true) (suc z) a) →
      D B Γ (unary (imageSyntax P true) (suc z) b) →
      D B Γ (imageRelation (parallelRelation (imageExchange P true)) true a b) →
      G B Γ Ann ty ![a] → G B Γ Ann ty' ![b] →
      D B Γ (eqn ty ty')

def OpenParallelCoherentTypeAgree : Prop :=
  ∀ (s : Settings) (F Decl DA R TV HV M : Program 1) (bound : Program 3),
    let Pl := typedTermPrograms s F Decl DA R TV HV
    let V := zeroShiftSyntax Pl.syntaxGuard TV
    let Q := lexicalFreshWindow s F Decl DA R TV HV M
    let P := lexicalExchangePrograms s F Decl TV HV bound
    HeaderedSyntaxLeaf (unitAuxSyntax V TV) →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx a b ty ty' : OTerm α),
      D B Γ (imageRelation (parallelRelation (imageExchange P true)) true a b) →
      D B Γ (windowAt Q ctx ty a) → D B Γ (windowAt Q ctx ty' b) →
      D B Γ (eqn ty ty')

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeParallelAnnotationTargetsV1
