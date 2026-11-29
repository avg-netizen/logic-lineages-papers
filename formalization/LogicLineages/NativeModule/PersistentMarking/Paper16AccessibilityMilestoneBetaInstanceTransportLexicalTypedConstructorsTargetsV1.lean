module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSeedSelectionTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalAuxiliaryRowTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (z suc rawCons unary)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (annType annArgs)
open Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3
  (structuralSyntax structuralArgsSyntax structuralAdmission structuralArgsAdmission literalMember)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRawRequirementsTargetsV1
  (selectedTermRequirements selectedArgsRequirements)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (LexicalPrograms lexicalReport)

def typedTermPrograms (s : Settings) (F D DA R TV HV : Program 1) : LexicalPrograms :=
  let Ann := annType F D
  ⟨structuralSyntax Ann TV HV,Ann,structuralAdmission s Ann TV HV,
    selectedTermRequirements R Ann (annArgs F D) DA⟩

def typedArgsPrograms (s : Settings) (F D DA R TV HV : Program 1) : LexicalPrograms :=
  let Ann := annType F D
  let Args := annArgs F D
  ⟨structuralArgsSyntax Ann TV HV,Args,structuralArgsAdmission s Ann TV HV,
    selectedArgsRequirements R Ann Args DA⟩

def OpenLexicalTypedArgsCons : Prop :=
  ∀ (s : Settings) (F Decl DA R TV HV : Program 1) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (ctx head tail ty tys : OTerm α),
    let P := typedTermPrograms s F Decl DA R TV HV
    let A := typedArgsPrograms s F Decl DA R TV HV
    D B Γ (lexicalReport P ctx head ty) →
    D B Γ (lexicalReport A ctx tail tys) →
    D B Γ (lexicalReport A ctx (rawCons head tail) (rawCons ty tys))

def OpenLexicalTypedAuxiliary : Prop :=
  ∀ (s : Settings) (F Decl DA R TV HV : Program 1) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (ctx dom cod fn arg : OTerm α),
    let P := typedTermPrograms s F Decl DA R TV HV
    D B Γ (unary TV (suc z) dom ⊓ unary TV (suc z) cod) →
    D B Γ (unary (literalMember s.window.1) (suc z) dom ⊓
      unary (literalMember s.window.1) (suc z) cod) →
    D B Γ (lexicalReport P ctx fn (rawCons dom cod)) →
    D B Γ (lexicalReport P ctx arg dom) →
    D B Γ (lexicalReport P ctx (auxiliaryTerm dom cod fn arg) cod)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1
