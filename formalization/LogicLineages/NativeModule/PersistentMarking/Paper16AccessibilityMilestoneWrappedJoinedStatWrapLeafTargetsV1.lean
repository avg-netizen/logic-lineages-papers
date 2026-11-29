module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatWrapWindowTargetsV1
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalFiniteBlocksDefinitions

/-! Both original wrapped endpoint windows descend through the same
actual binder list to one common terminal context and result type. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatWrapLeafTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalClosedPrograms (allBlock)
open ID1Completion.InternalFiniteBlocks (block)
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
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (DeclarationTypeFit)
open Paper16AccessibilityMilestoneStructuralStackTypedContextTargetsV1 (typedContextGuard)
open Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapTargetsV1 (statLambdaWrapGraph)

def leafWindowsData {α : Type} (Q : Program 3) (cv : Program 1) (a b ctx ty : OTerm α) : Formula α :=
  unary cv (suc z) ctx ⊓ (windowAt Q ctx ty a ⊓ windowAt Q ctx ty b)

def leafWindowsMatrix {α : Type} (Q : Program 3) (cv : Program 1) (a b : OTerm α) :
    Formula (α ⊕ Fin 2) :=
  leafWindowsData Q cv (a.relabel Sum.inl) (b.relabel Sum.inl) (.var (.inr 0)) (.var (.inr 1))

def hasLeafWindows {α : Type} (Q : Program 3) (cv : Program 1) (a b : OTerm α) : Formula α :=
  block (leafWindowsMatrix Q cv a b)

def wrappedLeafClause {α : Type} (Q : Program 3) (cv : Program 1)
    (binders a b ctx ty q r : OTerm α) : Formula α :=
  (unary cv (suc z) ctx).imp ((statLambdaWrapGraph q binders a).imp
    ((statLambdaWrapGraph r binders b).imp ((windowAt Q ctx ty q).imp
      ((windowAt Q ctx ty r).imp (hasLeafWindows Q cv a b)))))

def wrappedLeafMatrix {α : Type} (Q : Program 3) (cv : Program 1) (binders a b : OTerm α) :
    Formula (α ⊕ Fin 4) :=
  wrappedLeafClause Q cv (binders.relabel Sum.inl) (a.relabel Sum.inl) (b.relabel Sum.inl)
    (.var (.inr 0)) (.var (.inr 1)) (.var (.inr 2)) (.var (.inr 3))

def wrappedLeafRow {α : Type} (Q : Program 3) (cv : Program 1) (binders a b : OTerm α) : Formula α :=
  allBlock (wrappedLeafMatrix Q cv binders a b)

def wrappedLeafMotive {α : Type} (Q : Program 3) (cv : Program 1) (a b : OTerm α) :
    Formula (α ⊕ Fin 1) :=
  wrappedLeafRow Q cv (.var (.inr 0)) (a.relabel Sum.inl) (b.relabel Sum.inl)

def OpenStatWrappedLeafWindows : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (F Decl DA R TV HV fallback : Program 1),
    let s := fixed S K
    let Pl := typedTermPrograms s F Decl DA R TV HV
    let V := zeroShiftSyntax Pl.syntaxGuard TV
    let Q := lexicalFreshWindow s F Decl DA R TV HV (namedMeasureBase (actualTermMeasure fallback))
    let cv := typedContextGuard TV
    DeclarationTypeFit Decl → HeaderedSyntaxLeaf V →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (binders ctx ty q r a b : OTerm α),
      D B Γ (unary cv (suc z) ctx) →
      D B Γ (statLambdaWrapGraph q binders a) → D B Γ (statLambdaWrapGraph r binders b) →
      D B Γ (windowAt Q ctx ty q) → D B Γ (windowAt Q ctx ty r) →
      D B Γ (hasLeafWindows Q cv a b)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatWrapLeafTargetsV1
