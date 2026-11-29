module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalInnerInstanceExistsTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonExistsTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (lexicalReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1 (typedTermPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyTargetsV1
  (lexicalInstanceProgram lexicalInstanceSyntax)

def OpenLexicalSingletonGraph {α : Type} (U : Program 2) (B : Positive (Fin 1))
    (Γ : List (Formula α)) (arg raw : OTerm α) (goal : Formula α) : Prop :=
  ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (image : OTerm β),
    (∀ f ∈ Γ, f.relabel j ∈ Δ) →
    D B Δ (programGraph U (suc image) ![arg.relabel j,raw.relabel j]) →
    D B Δ (goal.relabel j)

def OpenLexicalSingletonExists : Prop :=
  ∀ (s : Settings) (F Decl DA R TV HV : Program 1) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (src arg raw ty : OTerm α) (goal : Formula α),
    let P := typedTermPrograms s F Decl DA R TV HV
    let Va := lexicalInstanceSyntax F Decl TV HV
    D B Γ (unary Va (suc z) arg) →
    D B Γ (lexicalReport P src raw ty) →
    OpenLexicalSingletonGraph (lexicalInstanceProgram F Decl TV HV) B Γ arg raw goal →
    D B Γ goal

def OpenLexicalSingletonTypedExists : Prop :=
  ∀ (s : Settings) (F Decl DA R TV HV : Program 1) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (ctx dom arg raw ty : OTerm α) (goal : Formula α),
    let P := typedTermPrograms s F Decl DA R TV HV
    let U := lexicalInstanceProgram F Decl TV HV
    D B Γ (lexicalReport P ctx arg dom) →
    D B Γ (lexicalReport P (rawCons dom ctx) raw ty) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (image : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (programGraph U (suc image) ![arg.relabel j,raw.relabel j]) →
      D B Δ (lexicalReport P (ctx.relabel j) image (ty.relabel j)) →
      D B Δ (goal.relabel j)) →
    D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonExistsTargetsV1
