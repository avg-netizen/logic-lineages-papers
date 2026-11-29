module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalHeadRowsTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedHeadTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z unary)
open NumberedWindowInternalCoverSelectedGrammarOrdinaryOwnTargets (ordinaryKey)
open NumberedWindowInternalCoverNumberedLayerTargets (numberedTerm)
open Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3 (literalMember)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1
  (typedTermPrograms typedArgsPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (lexicalReport)

def LexicalHeadReports {α : Type} (s : Settings) (HV : Program 1)
    (B : Positive (Fin 1)) (Γ : List (Formula α)) (head : OTerm α) : Prop :=
  D B Γ (unary HV (suc z) head) ∧
  D B Γ (unary (conjunction HV (literalMember s.window.2)) (suc z) head)

def LexicalNumberedTypeReports {α : Type} (s : Settings) (TV : Program 1)
    (B : Positive (Fin 1)) (Γ : List (Formula α)) (ty : OTerm α) : Prop :=
  D B Γ (unary TV (suc z) ty) ∧
  D B Γ (unary (conjunction TV (literalMember s.window.1)) (suc z) ty)

def OpenLexicalTypedOrdinaryIntro : Prop :=
  ∀ (s : Settings) (F Decl DA R TV HV : Program 1) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (ctx head args ty fieldTypes : OTerm α),
    let P := typedTermPrograms s F Decl DA R TV HV
    let A := typedArgsPrograms s F Decl DA R TV HV
    LexicalHeadReports s HV B Γ head →
    D B Γ (unary Decl ty head) →
    D B Γ (unary DA fieldTypes head) →
    D B Γ (lexicalReport A ctx args fieldTypes) →
    D B Γ (lexicalReport P ctx (ordinaryKey head args) ty)

def OpenLexicalTypedNumberedIntro : Prop :=
  ∀ (s : Settings) (F Decl DA R TV HV : Program 1) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (ctx head ty mark base extras fieldTypes extraTypes : OTerm α),
    let P := typedTermPrograms s F Decl DA R TV HV
    let A := typedArgsPrograms s F Decl DA R TV HV
    LexicalHeadReports s HV B Γ head →
    LexicalNumberedTypeReports s TV B Γ ty →
    D B Γ (unary DA fieldTypes head) →
    D B Γ (lexicalReport A ctx base fieldTypes) →
    D B Γ (lexicalReport A ctx extras extraTypes) →
    D B Γ (lexicalReport P ctx (numberedTerm head ty mark base extras) ty)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedHeadTargetsV1
