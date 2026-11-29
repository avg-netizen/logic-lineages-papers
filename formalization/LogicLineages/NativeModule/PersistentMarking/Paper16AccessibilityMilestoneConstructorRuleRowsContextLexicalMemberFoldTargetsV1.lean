module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalArgsConsSourceTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCoherentWindowTargetsV3
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseParsedFoldSyntaxProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipTargets

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextLexicalMemberFoldTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptance (branch constantZero)
open ID1Completion.InternalLessThan (constantOne)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseParsedFoldSyntaxProof (positiveGraph)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z unary)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (lexicalReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1
  (typedTermPrograms typedArgsPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (LexicalPrograms)
open Paper16AccessibilityMilestoneStructuralStackCoherentWindowTargetsV3 (lexicalBase)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (annType)

def lexicalPresent {α : Type} (P : LexicalPrograms) (ctx raw : OTerm α) : Formula α :=
  programGraph (branch (lexicalBase P) (constantZero 2) (constantOne 2)) (suc z) ![ctx,raw]

def memberCondition {α : Type} (P A : LexicalPrograms) (ctx key raw scratch : OTerm α) : Formula α :=
  (memberGraph scratch key).imp ((lexicalPresent A ctx raw).imp (lexicalPresent P ctx key))

def memberMotive {α : Type} (P A : LexicalPrograms) (ctx key : OTerm α) : Formula (α ⊕ Fin 2) :=
  memberCondition P A (ctx.relabel Sum.inl) (key.relabel Sum.inl) (.var (.inr 0)) (.var (.inr 1))

/-- A member of a positively parsed, lexically admitted source
argument list inherits the term lexical report at its actual annotation. -/
def OpenLexicalArgsMember : Prop :=
  ∀ (s : Settings) (F Decl DA R TV HV : Program 1) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (ctx key keyTy raw scratch argsTy : OTerm α),
    let P := typedTermPrograms s F Decl DA R TV HV
    let A := typedArgsPrograms s F Decl DA R TV HV
    D B Γ (positiveGraph raw scratch) → D B Γ (memberGraph scratch key) →
    D B Γ (lexicalReport A ctx raw argsTy) → D B Γ (unary (annType F Decl) keyTy key) →
    D B Γ (lexicalReport P ctx key keyTy)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextLexicalMemberFoldTargetsV1
