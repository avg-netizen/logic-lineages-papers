module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangePositiveFirstTickTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralRunTerminalFlagProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralFunctionGuardFieldsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

/-! Frozen target SHA-256 `f33860a67f3249181a83c55614a85b1cc236652917da8f6f0665aca7296ca9da`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangePositiveFirstTickProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalControlGraphSupportProof (programRename outputTransport)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSupportProof (symm sucNeZeroApply)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralDescendingTickSupportProof (tickFrameCases)
open NumberedWindowInternalLiteralFirstTickAllCasesProof (TickAt exact_OpenPhysicalFirstTickCases)
open NumberedWindowInternalLiteralFunctionGuardFieldsProof (moveBit)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalLiteralRunTerminalFlagProof (exact_OpenTerminalFirstTickFlag)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z)
open NumberedWindowInternalSparseRawRun (ownRun)
open NumberedWindowInternalSparseRawTick (rootCall)
open NumberedWindowInternalSparseRawFunctionFrame (chosenFrame)
open Paper16AccessibilityMilestoneSharedExchangePositiveFirstTickTargetsV1

attribute [local irreducible] programGraph

private theorem positiveFrameCall (P F T : Program 3) {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
    (q w r frame : OTerm α) (goal : Formula α)
    (accepted : D B Γ (bit (ownRun P F) ![q,w,r]))
    (call : D B Γ (programGraph T frame ![q,w,r]))
    (tick : D B Γ (TickAt P F z frame q w r))
    (use : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (pred : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      D B Δ (programGraph T (suc pred) ![q.relabel j,w.relabel j,r.relabel j]) →
      D B Δ (TickAt P F z (suc pred) (q.relabel j) (w.relabel j) (r.relabel j)) →
      D B Δ (goal.relabel j)) :
    D B Γ goal := by
  apply tickFrameCases P F q w r frame goal tick
  · intro Ω keep terminal
    have run := accepted.map (Derivation.weakening keep)
    obtain ⟨wrong⟩ := exact_OpenTerminalFirstTickFlag P F q w r z terminal run
    exact ⟨Derivation.explosion (sucNeZeroApply (symm wrong))⟩
  · intro β j Δ n keep field measured
    have moved := renameInto call j Δ keep
    simp only [programRename,tripleInputsRename] at moved
    exact use β j Δ n keep
      (outputTransport T (frame.relabel j) (suc n) ![q.relabel j,w.relabel j,r.relabel j] field moved)
      measured

theorem exact_OpenPositiveFirstTick : OpenPositiveFirstTick := by
  intro P F B α Γ q w r goal accepted root useFunction useFallback
  apply exact_OpenPhysicalFirstTickCases P F q w r goal
  · intro β j Δ frame keep _ call tick
    apply positiveFrameCall P F chosenFrame (q.relabel j) (w.relabel j) (r.relabel j) frame
      (goal.relabel j) (moveBit (ownRun P F) q w r j Δ keep accepted) call tick
    intro γ k Ω n stay fact measured
    let m := k ∘ j
    have keepBoth : ∀ p ∈ Γ, p.relabel m ∈ Ω := by
      intro p used
      simpa only [m,formulaRelabelComposition] using stay _ (keep p used)
    have out := useFunction γ m Ω n keepBoth
      (by simpa only [m,Term.relabel_relabel] using fact)
      (by simpa only [m,Term.relabel_relabel] using measured)
    simpa only [m,formulaRelabelComposition] using out
  · intro β j Δ flag keep good call tick
    have run := moveBit (ownRun P F) q w r j Δ keep accepted
    have unit := exact_OpenTerminalFirstTickFlag P F (q.relabel j) (w.relabel j) (r.relabel j) flag tick run
    exact root β j Δ keep good
      (outputTransport (rootCall P) flag (suc z) ![q.relabel j,w.relabel j,r.relabel j] unit call)
  · intro β j Δ frame keep call tick
    apply positiveFrameCall P F F (q.relabel j) (w.relabel j) (r.relabel j) frame
      (goal.relabel j) (moveBit (ownRun P F) q w r j Δ keep accepted) call tick
    intro γ k Ω n stay fact measured
    let m := k ∘ j
    have keepBoth : ∀ p ∈ Γ, p.relabel m ∈ Ω := by
      intro p used
      simpa only [m,formulaRelabelComposition] using stay _ (keep p used)
    have out := useFallback γ m Ω n keepBoth
      (by simpa only [m,Term.relabel_relabel] using fact)
      (by simpa only [m,Term.relabel_relabel] using measured)
    simpa only [m,formulaRelabelComposition] using out

#print axioms exact_OpenPositiveFirstTick

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangePositiveFirstTickProofV1
