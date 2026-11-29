module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixLambdaTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalLambdaSourceTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1 (typedTermPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (LexicalPrograms lexicalReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalStructuralLambdaTargetsV1 (LexicalBinderGuards)

def OpenLexicalTypeTransport : Prop :=
  ∀ (P : LexicalPrograms) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx raw ty ty' : OTerm α),
    D B Γ (eqn ty ty') → D B Γ (lexicalReport P ctx raw ty) → D B Γ (lexicalReport P ctx raw ty')

def OpenLexicalLambdaSource : Prop :=
  ∀ (s : Settings) (F Decl DA R TV HV : Program 1) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (ctx dom body ty : OTerm α) (goal : Formula α),
    let P := typedTermPrograms s F Decl DA R TV HV
    D B Γ (lexicalReport P ctx (lambdaTerm dom body) ty) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (cod : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (eqn (ty.relabel j) (rawCons (dom.relabel j) cod)) →
      LexicalBinderGuards s TV B Δ (dom.relabel j) cod →
      D B Δ (lexicalReport P (rawCons (dom.relabel j) (ctx.relabel j)) (body.relabel j) cod) →
      D B Δ (goal.relabel j)) →
    D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalLambdaSourceTargetsV1
