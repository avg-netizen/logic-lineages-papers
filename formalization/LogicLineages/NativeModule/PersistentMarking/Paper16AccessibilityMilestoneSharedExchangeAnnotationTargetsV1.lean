module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeCalibrationTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLexicalCoherentFreshTargetsV3
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierShapeTargetsV2

/-! The actual raw structural term exchange preserves the intrinsic
result annotation read at each child. Two independent lexical reports
can thus supply one typed memo fiber at the same parent context. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeAnnotationTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralNormalizedAuxSyntaxProof (unitAuxSyntax)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1 (typedTermPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (lexicalReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftTargetsV1 (zeroShiftSyntax)
open Paper16AccessibilityMilestoneBetaTargetProgramLexicalCoherentFreshTargetsV3 (lexicalFreshWindow)
open Paper16AccessibilityMilestoneCarrierShapeTargetsV2 (HeaderedSyntaxLeaf)
open Paper16AccessibilityMilestoneSharedExchangeCalibrationTargetsV1 (lexicalExchangePrograms)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (annType)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)
open Paper16AccessibilityMilestoneStructuralStackExchangeObservedAttachTargetsV1 (structuralExchangeProgram)

def OpenStructuralExchangeAnnotation : Prop :=
  ∀ (s : Settings) (F Decl TV HV : Program 1) (bound : Program 3),
    let X := structuralExchangeProgram (lexicalExchangePrograms s F Decl TV HV bound)
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (a b t u : OTerm α),
      G B Γ X (suc z) ![a,b] →
      G B Γ (annType F Decl) t ![a] →
      G B Γ (annType F Decl) u ![b] →
      D B Γ (eqn t u)

def OpenLexicalExchangeTypeAgree : Prop :=
  ∀ (s : Settings) (F Decl DA R TV HV : Program 1) (bound : Program 3),
    let P := typedTermPrograms s F Decl DA R TV HV
    let X := structuralExchangeProgram (lexicalExchangePrograms s F Decl TV HV bound)
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx a b t u : OTerm α),
      G B Γ X (suc z) ![a,b] →
      D B Γ (lexicalReport P ctx a t) →
      D B Γ (lexicalReport P ctx b u) →
      D B Γ (eqn t u)

def OpenCoherentExchangeTypeAgree : Prop :=
  ∀ (s : Settings) (F Decl DA R TV HV M : Program 1) (bound : Program 3),
    let P := typedTermPrograms s F Decl DA R TV HV
    let V := zeroShiftSyntax P.syntaxGuard TV
    let Q := lexicalFreshWindow s F Decl DA R TV HV M
    let X := structuralExchangeProgram (lexicalExchangePrograms s F Decl TV HV bound)
    HeaderedSyntaxLeaf (unitAuxSyntax V TV) →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx a b t u : OTerm α),
      G B Γ X (suc z) ![a,b] →
      D B Γ (windowAt Q ctx t a) →
      D B Γ (windowAt Q ctx u b) →
      D B Γ (eqn t u)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeAnnotationTargetsV1
