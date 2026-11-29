module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalAuxiliaryInputsTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalAuxiliarySourceTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z unary rawCons)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3 (literalMember)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1 (typedTermPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (lexicalReport)

def OpenLexicalAuxiliarySource : Prop :=
  ∀ (s : Settings) (F Decl DA R TV HV : Program 1) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (ctx dom cod fn arg ty : OTerm α) (goal : Formula α),
    let P := typedTermPrograms s F Decl DA R TV HV
    D B Γ (lexicalReport P ctx (auxiliaryTerm dom cod fn arg) ty) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)), (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (eqn (ty.relabel j) (cod.relabel j)) →
      D B Δ (unary TV (suc z) (dom.relabel j) ⊓ unary TV (suc z) (cod.relabel j)) →
      D B Δ (unary (literalMember s.window.1) (suc z) (dom.relabel j) ⊓
        unary (literalMember s.window.1) (suc z) (cod.relabel j)) →
      D B Δ (lexicalReport P (ctx.relabel j) (fn.relabel j) (rawCons (dom.relabel j) (cod.relabel j))) →
      D B Δ (lexicalReport P (ctx.relabel j) (arg.relabel j) (dom.relabel j)) →
      D B Δ (goal.relabel j)) →
    D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalAuxiliarySourceTargetsV1
