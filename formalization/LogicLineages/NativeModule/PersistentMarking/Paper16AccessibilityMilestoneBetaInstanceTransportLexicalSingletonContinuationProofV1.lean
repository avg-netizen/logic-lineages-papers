module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonExistsTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonLambdaBetaTransportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonContinuationProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralSingletonLambdaBetaTransportProof (exact_OpenInstanceBodyTransport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonExistsTargetsV1 (OpenLexicalSingletonGraph)

attribute [local irreducible] programGraph

theorem exact_SingletonContinuationRetape (U : Program 2) (B : Positive (Fin 1))
    (α β : Type) (Γ : List (Formula α)) (Δ : List (Formula β))
    (j : α → β) (arg raw : OTerm α) (shape : OTerm β) (goal : Formula α)
    (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ)
    (same : D B Δ (eqn (raw.relabel j) shape))
    (use : OpenLexicalSingletonGraph U B Γ arg raw goal) :
    OpenLexicalSingletonGraph U B Δ (arg.relabel j) shape (goal.relabel j) := by
  intro γ k Ξ image keep' result
  let m := k ∘ j
  have equal := renameInto same k Ξ keep'
  simp only [eqnRelabel] at equal
  have actual := exact_OpenInstanceBodyTransport U
    (ID1Completion.InternalTagArithmeticSyntaxProof.suc image) ((arg.relabel j).relabel k)
    (shape.relabel k) ((raw.relabel j).relabel k) (equal.map symm) result
  have retain : ∀ f ∈ Γ, f.relabel m ∈ Ξ := by
    intro f mem
    exact (formulaRelabelComposition j k f) ▸ keep' (f.relabel j) (keep f mem)
  rw [formulaRelabelComposition]
  exact use γ m Ξ image retain (by simpa only [m,Term.relabel_relabel] using actual)

#print axioms exact_SingletonContinuationRetape

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonContinuationProofV1
