module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalDropRepeatTargetsV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.SourceComputabilityCompletion.SixSol20261112.Integration.GraphCongruenceProof

/-! The physical drop recursion is compared branch by branch with the original
numeric repeat. The corresponding stored-context proof used this comparison privately. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalDropRepeatProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (constantZero branch)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover programCases)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalNumericIteration (repeatStep)
open ID1Completion.InternalNumericIterationSupportProof (repeatZeroValue)
open ID1Completion.InternalTagArithmeticSyntaxProof (z)
open ID1Completion.SourceComputabilityCompletion.SixSol20261112.Integration (ProgramGraphEquivalent)
open ID1Completion.SourceComputabilityCompletion.SixSol20261112.Integration.GraphCongruenceProof
  (equivalentRefl recursionCongruence)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open LogicLineages.ComputabilityKnowledge.GorbowPRInternalControl (conditional)
open NumberedWindowInternalCoverLexicalSlotTargets
open NumberedWindowInternalSparseFieldCell (cellTail)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename tripleInputsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (inputsRename)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackLexicalTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem wireAt (p : Program 1) (i : Fin 3) (out : OTerm α) (tape : Fin 3 → OTerm α)
    (graph : G B Γ p out ![tape i]) :
    G B Γ (.composition p (fun _ : Fin 1 => .projection i)) out tape := by
  apply compositionValue p (fun _ : Fin 1 => .projection i) out tape ![tape i] graph
  intro j
  obtain rfl := Fin.eq_zero j
  exact projectionValue i tape

private theorem branchWires (out val : OTerm α) (tape : Fin 3 → OTerm α)
    (tailRead : G B Γ cellTail val ![tape 1]) :
    G B Γ dropStep out tape ↔ G B Γ (repeatStep dropOneContext) out tape := by
  let origin : Fin 3 → Program 3 := ![.projection 1,constantZero 3,dropTail]
  let thinned : Fin 3 → Program 1 := ![.projection 0,constantZero 1,cellTail]
  let args : Fin 3 → OTerm α := ![tape 1,z,val]
  let single : Fin 1 → OTerm α := ![tape 1]
  have original : ∀ i, G B Γ (origin i) (args i) tape := by
    intro i
    exact Fin.cases (projectionValue 1 tape)
      (Fin.cases (constantZeroValue tape)
        (Fin.cases (wireAt cellTail 1 val tape tailRead) (fun j => Fin.elim0 j))) i
  have next : ∀ i, G B Γ (thinned i) (args i) single := by
    intro i
    exact Fin.cases (projectionValue 0 single)
      (Fin.cases (constantZeroValue single) (Fin.cases tailRead (fun j => Fin.elim0 j))) i
  have project : ∀ i : Fin 1, G B Γ (.projection 1) (single i) tape := by
    intro i
    obtain rfl := Fin.eq_zero i
    exact projectionValue 1 tape
  constructor
  · intro old
    have cond := compositionRecover conditional origin out tape args old original
    have drop : G B Γ dropOneContext out single :=
      compositionValue conditional thinned out single args cond next
    exact wireAt dropOneContext 1 out tape drop
  · intro repeated
    have unaryRun := compositionRecover dropOneContext (fun _ : Fin 1 => .projection 1)
      out tape single repeated project
    have cond := compositionRecover conditional thinned out single args unaryRun next
    exact compositionValue conditional origin out tape args cond original

private theorem sameStep : ProgramGraphEquivalent dropStep (repeatStep dropOneContext) := by
  intro B α Γ out tape
  have direction (p q : Program 3)
      (convert : ∀ (β : Type) (Δ : List (Formula β)) (r tail : OTerm β)
        (xs : Fin 3 → OTerm β), G B Δ cellTail tail ![xs 1] → G B Δ p r xs → G B Δ q r xs) :
        Nonempty (Derivation B Γ ((programGraph p out tape).imp (programGraph q out tape))) := by
    let source := programGraph p out tape
    let context := source :: Γ
    have supplied : G B context p out tape := ⟨Derivation.hypothesis List.mem_cons_self⟩
    have target : G B context q out tape := by
      apply programCases cellTail ![tape 1] (programGraph q out tape)
      intro β j Δ tail keep read
      rw [inputsRename] at read
      rw [programRename]
      have moved := renameInto supplied j Δ keep
      rw [programRename] at moved
      exact convert β Δ (out.relabel j) tail (fun i => (tape i).relabel j) read moved
    exact target.map Derivation.implicationIntroduction
  obtain ⟨fwd⟩ := direction dropStep (repeatStep dropOneContext)
    (fun β Δ r tail xs read => (branchWires r tail xs read).mp)
  obtain ⟨back⟩ := direction (repeatStep dropOneContext) dropStep
    (fun β Δ r tail xs read => (branchWires r tail xs read).mpr)
  exact ⟨Derivation.conjunctionIntroduction fwd back⟩

open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalDropRepeatTargetsV1

theorem exact_OpenLexicalDropRepeat : OpenLexicalDropRepeat :=
  recursionCongruence (equivalentRefl (.projection (0 : Fin 1))) sameStep

#print axioms exact_OpenLexicalDropRepeat

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalDropRepeatProofV1
