module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedLambdaTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalJoinReportTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc unary)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicTargetsV1
  (lexicalWindowReport LexicalIntrinsicReports)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedLambdaTargetsV1 (LexicalStaticTermReports)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalJoinReportTargetsV1 (lexicalJoinReport)

structure LexicalPrograms where
  syntaxGuard : Program 1
  annotation : Program 1
  admission : Program 1
  requirements : Program 1

def lexicalReport {α : Type} (P : LexicalPrograms) (ctx raw ty : OTerm α) : Formula α :=
  lexicalWindowReport P.syntaxGuard P.annotation P.admission P.requirements ctx raw ty

def lexicalData {α : Type} (B : Positive (Fin 1)) (Γ : List (Formula α))
    (P : LexicalPrograms) (ctx raw ty parsed need : OTerm α) : Prop :=
  LexicalIntrinsicReports B Γ P.syntaxGuard P.annotation P.admission P.requirements ctx raw ty parsed need

def OpenLexicalTypedJoin : Prop :=
  ∀ (left right parent : LexicalPrograms) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (ctx rawLeft leftTy rawRight rightTy rawParent parentTy : OTerm α),
    D B Γ (lexicalReport left ctx rawLeft leftTy) →
    D B Γ (lexicalReport right ctx rawRight rightTy) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β))
      (parsedLeft parsedRight leftNeed rightNeed joined : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      lexicalData B Δ left (ctx.relabel j) (rawLeft.relabel j) (leftTy.relabel j) parsedLeft leftNeed →
      lexicalData B Δ right (ctx.relabel j) (rawRight.relabel j) (rightTy.relabel j) parsedRight rightNeed →
      D B Δ (lexicalJoinReport leftNeed rightNeed joined) →
      LexicalStaticTermReports B Δ parent.syntaxGuard parent.annotation parent.admission
        (rawParent.relabel j) (parentTy.relabel j) ∧
      D B Δ (unary parent.requirements (suc joined) (rawParent.relabel j))) →
    D B Γ (lexicalReport parent ctx rawParent parentTy)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1
