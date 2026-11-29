module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesArgumentTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderCasesProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderReadProofV2
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.SourceComputabilityCompletion.Continuation20261114.HeadWindowBooleanRange.ProgramRangeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof

/-! Every accepted argument carries an exact-one membership bit at the
physical scratch graph for a particular constructor coordinate. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesArgumentProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchElim)
open ID1Completion.InternalAcceptanceSupportProof (programCases compositionRecover)
open ID1Completion.InternalControlGraphSupportProof (projectionValue programRename outputTransport)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z eqn sucRelabel zRelabel)
open ID1Completion.SourceComputabilityCompletion.Continuation20261114.HeadWindowBooleanRange.ProgramRangeProof
  (Ranged containsRange compositionRange)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (inputsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseScratchMembership (scratchMember)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open Paper16AccessibilityMilestoneConstructorCoordinatesArgumentTargetsV1
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderCasesProofV2 (stationaryCases)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderReadProofV2 (atEndpointValue)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (hyp wk)

attribute [local irreducible] programGraph

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem slotMemberRange (p : Program 1) : Ranged (slotMember p) :=
  compositionRange scratchMember _ containsRange

private theorem recoverBag (p : Program 1) (x a : OTerm α) (goal : Formula α)
    (held : Nonempty (Derivation B Γ (programGraph (slotMember p) (suc z) ![x,a])))
    (use : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (b : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      Nonempty (Derivation B Δ (unary p b (x.relabel j))) →
      Nonempty (Derivation B Δ (memberGraph b (a.relabel j))) →
      Nonempty (Derivation B Δ (goal.relabel j))) :
    Nonempty (Derivation B Γ goal) := by
  apply programCases p ![x] goal
  intro β j Δ bag keep read
  rw [inputsRename] at read
  have accepted := renameInto held j Δ keep
  simp only [programRename,sucRelabel,zRelabel,binaryInputsRename] at accepted
  let t : Fin 2 → OTerm β := ![x.relabel j,a.relabel j]
  have member : Nonempty (Derivation B Δ (memberGraph bag (a.relabel j))) := by
    apply compositionRecover scratchMember
      ![.composition p (fun _ : Fin 1 => .projection 0), .projection 1]
      (suc z) t ![bag,a.relabel j] accepted
    intro i
    exact Fin.cases (atEndpointValue p 0 t bag read)
      (Fin.cases (projectionValue 1 t) (fun k => Fin.elim0 k)) i
  exact use β j Δ bag keep read member

theorem exact_ConstructorArgumentCases : ConstructorArgumentCases := by
  intro i L types B α Γ x a goal held use
  let ps := scratchBag i L types false
  let es := scratchBag i L types true
  let base := slotMember ps
  let extra := slotMember es
  apply programCases base ![x,a] goal
  intro β j Δ v keep scanned
  rw [binaryInputsRename] at scanned
  let p := x.relabel j
  let q := a.relabel j
  let t : Fin 2 → OTerm β := ![p,q]
  have accepted := renameInto held j Δ keep
  simp only [programRename,sucRelabel,zRelabel,binaryInputsRename] at accepted
  have branchCases := slotMemberRange ps B β Δ v t scanned
  have finish (extras : Bool) (rel : Formula β)
      (localMember : Nonempty (Derivation B (rel :: Δ)
        (programGraph (slotMember (scratchBag i L types extras)) (suc z) t))) :
      Nonempty (Derivation B (rel :: Δ) (goal.relabel j)) := by
    apply recoverBag (scratchBag i L types extras) p q (goal.relabel j) localMember
    intro γ k Ω bag stay read member
    have retain (f : Formula α) (hf : f ∈ Γ) : f.relabel (k ∘ j) ∈ Ω := by
      simpa only [formulaRelabelComposition] using stay (f.relabel j)
        (List.mem_cons_of_mem rel (keep f hf))
    rw [formulaRelabelComposition]
    simp only [p,q,Term.relabel_relabel] at read member
    exact use extras γ (k ∘ j) Ω bag retain read member
  apply stationaryCases branchCases
  · have miss : Nonempty (Derivation B (eqn v z :: Δ) (programGraph base z t)) :=
      outputTransport base v z t hyp (wk scanned)
    apply finish true (eqn v z)
    exact zeroBranchElim base extra (literal 2 1) (suc z) t miss (wk accepted)
  · apply finish false (eqn v (suc z))
    exact outputTransport base v (suc z) t hyp (wk scanned)

#print axioms exact_ConstructorArgumentCases

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesArgumentProofV1
