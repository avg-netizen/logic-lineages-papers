module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedLambdaTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmissionOpenTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalStructuralLambdaTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z rawCons unary)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (annType)
open Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3
  (structuralSyntax structuralAdmission literalMember)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedLambdaTargetsV1
  (LexicalStaticTermReports)

def StructuralStatic {α : Type} (s : Settings) (F Decl TV HV : Program 1)
    (B : Positive (Fin 1)) (Γ : List (Formula α)) (raw ty : OTerm α) : Prop :=
  let Ann := annType F Decl
  LexicalStaticTermReports B Γ (structuralSyntax Ann TV HV) Ann
    (structuralAdmission s Ann TV HV) raw ty

def LexicalBinderGuards {α : Type} (s : Settings) (TV : Program 1)
    (B : Positive (Fin 1)) (Γ : List (Formula α)) (dom cod : OTerm α) : Prop :=
  D B Γ (unary (conjunction TV (literalMember s.window.1)) (suc z) dom) ∧
  D B Γ (unary (literalMember s.window.1) (suc z) (rawCons dom cod))

def OpenLexicalStructuralLambda : Prop :=
  ∀ (s : Settings) (F Decl TV HV : Program 1) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (dom body cod : OTerm α),
    D B Γ (unary (annType F Decl) cod body) →
    (StructuralStatic s F Decl TV HV B Γ (lambdaTerm dom body) (rawCons dom cod) ↔
      LexicalBinderGuards s TV B Γ dom cod ∧ StructuralStatic s F Decl TV HV B Γ body cod)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalStructuralLambdaTargetsV1
