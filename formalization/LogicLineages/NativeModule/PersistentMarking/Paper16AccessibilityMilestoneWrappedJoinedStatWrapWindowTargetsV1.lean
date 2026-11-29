module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLambdaStampTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapTargetsV1
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListInductionDefinitions

/-! The actual numbered stamp interpolation follows an arbitrary
physical binder list and retains the original outer Q fiber. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatWrapWindowTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalClosedPrograms (allBlock)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowInternalCoverNamedLeafMeasureTargets (namedMeasureBase)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1 (typedTermPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftTargetsV1 (zeroShiftSyntax)
open Paper16AccessibilityMilestoneBetaTargetProgramLexicalCoherentFreshTargetsV3 (lexicalFreshWindow)
open Paper16AccessibilityMilestoneCarrierShapeTargetsV2 (HeaderedSyntaxLeaf)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureTargetsV1 (actualTermMeasure)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (DeclarationTypeFit)
open Paper16AccessibilityMilestoneStructuralStackTypedContextTargetsV1 (typedContextGuard)
open Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapTargetsV1 (statLambdaWrapGraph)

def wrappedWindowClause {α : Type} (Q : Program 3) (cv : Program 1)
    (binders old new ctx ty q r : OTerm α) : Formula α :=
  (unary cv (suc z) ctx).imp ((statLambdaWrapGraph q binders old).imp
    ((statLambdaWrapGraph r binders new).imp ((windowAt Q ctx ty q).imp (windowAt Q ctx ty r))))

def wrappedWindowMatrix {α : Type} (Q : Program 3) (cv : Program 1)
    (binders old new : OTerm α) : Formula (α ⊕ Fin 4) :=
  wrappedWindowClause Q cv (binders.relabel Sum.inl) (old.relabel Sum.inl) (new.relabel Sum.inl)
    (.var (.inr 0)) (.var (.inr 1)) (.var (.inr 2)) (.var (.inr 3))

def wrappedWindowRow {α : Type} (Q : Program 3) (cv : Program 1)
    (binders old new : OTerm α) : Formula α :=
  allBlock (wrappedWindowMatrix Q cv binders old new)

def wrappedWindowMotive {α : Type} (Q : Program 3) (cv : Program 1)
    (old new : OTerm α) : Formula (α ⊕ Fin 1) :=
  wrappedWindowRow Q cv (.var (.inr 0)) (old.relabel Sum.inl) (new.relabel Sum.inl)

def OpenStatWrappedStampWindow : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (F Decl DA R TV HV fallback : Program 1),
    let s := fixed S K
    let Pl := typedTermPrograms s F Decl DA R TV HV
    let V := zeroShiftSyntax Pl.syntaxGuard TV
    let Q := lexicalFreshWindow s F Decl DA R TV HV (namedMeasureBase (actualTermMeasure fallback))
    DeclarationTypeFit Decl → HeaderedSyntaxLeaf V →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
      (binders ctx ty head stored high stamp bs es q r : OTerm α),
      D B Γ (unary (typedContextGuard TV) (suc z) ctx) →
      D B Γ (statLambdaWrapGraph q binders (labelOutput head stored high bs es)) →
      D B Γ (statLambdaWrapGraph r binders (labelOutput head stored stamp bs es)) →
      D B Γ (windowAt Q ctx ty q) →
      D B Γ (windowAt Q ctx ty r)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatWrapWindowTargetsV1
