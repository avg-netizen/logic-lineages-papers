module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectTypeTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectPrefixTermsTargetsV1

/-! The genuine final destination derives the typed windows of its ordered
physical prefix and of every original numbered owner in that prefix. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectPrefixWindowsTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowInternalCoverNamedLeafMeasureTargets (namedMeasureBase)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1 (typedTermPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftTargetsV1 (zeroShiftSyntax)
open Paper16AccessibilityMilestoneBetaTargetProgramLexicalCoherentFreshTargetsV3 (lexicalFreshWindow)
open Paper16AccessibilityMilestoneCarrierShapeTargetsV2 (HeaderedSyntaxLeaf)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureTargetsV1 (actualTermMeasure)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (DeclarationTypeFit)
open Paper16AccessibilityMilestoneWrappedJoinedSelectPrefixTermsTargetsV1
  (rawSelectOwnerTerm rawSelectApplyTerm rawSelectPrefixTerm)
open Spine (ArrowPrefix)

def PhysicalSelectPrefixWindows (Q : Program 3) (B : Positive (Fin 1)) {α : Type}
    (Γ : List (Formula α)) (ctx f k bs es : OTerm α) (τ : Ty) (fn : OTerm α) : List Ty → Prop
  | [] => D B Γ (windowAt Q ctx (numeral (encodeTy τ)) fn)
  | σ :: tail =>
    let cod := ArrowPrefix tail τ
    let owner := rawSelectOwnerTerm f k bs es σ
    D B Γ (windowAt Q ctx (numeral (encodeTy (.arrow σ cod))) fn) ∧
      D B Γ (windowAt Q ctx (numeral (encodeTy σ)) owner) ∧
      PhysicalSelectPrefixWindows Q B Γ ctx f k bs es τ (rawSelectApplyTerm σ cod fn owner) tail

def OpenSelectOwnedPrefixWindows : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (F Decl DA R TV HV fallback : Program 1),
    let s := fixed S K
    let Pl := typedTermPrograms s F Decl DA R TV HV
    let V := zeroShiftSyntax Pl.syntaxGuard TV
    let baseM := namedMeasureBase (actualTermMeasure fallback)
    let Q := lexicalFreshWindow s F Decl DA R TV HV baseM
    DeclarationTypeFit Decl → HeaderedSyntaxLeaf V →
    ∀ (domains : List Ty) (τ : Ty) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
      (ctx r f k bs es chosen : OTerm α),
      D B Γ (windowAt Q ctx (numeral (encodeTy τ)) r) →
      D B Γ (eqn r (rawSelectPrefixTerm f k bs es τ chosen domains)) →
      PhysicalSelectPrefixWindows Q B Γ ctx f k bs es τ chosen domains

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectPrefixWindowsTargetsV2
