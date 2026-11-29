module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesArgumentTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderCasesProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderReadProofV2
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesArgumentBoolProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof

/-! Every accepted argument carries an exact-one membership bit at the
physical scratch graph for a particular constructor coordinate. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesArgumentProofV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchElim)
open ID1Completion.InternalAcceptanceSupportProof (programCases compositionRecover)
open ID1Completion.InternalControlGraphSupportProof (projectionValue programRename compositionValue)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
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

open Paper16AccessibilityMilestoneConstructorCoordinatesArgumentBoolProofV1 (exact_ScratchMemberBoolean)

private theorem makeSlotMember (p : Program 1) (x a bag bit : OTerm α)
    (read : Nonempty (Derivation B Γ (unary p bag x)))
    (member : Nonempty (Derivation B Γ (programGraph scratchMember bit ![bag,a]))) :
    Nonempty (Derivation B Γ (programGraph (slotMember p) bit ![x,a])) := by
  let t : Fin 2 → OTerm α := ![x,a]
  apply compositionValue scratchMember
    ![.composition p (fun _ : Fin 1 => .projection 0), .projection 1] bit t ![bag,a] member
  intro i
  exact Fin.cases (atEndpointValue p 0 t bag read)
    (Fin.cases (projectionValue 1 t) (fun k => Fin.elim0 k)) i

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
  apply programCases ps ![x] goal
  intro β j Δ baseBag keep scanned
  rw [inputsRename] at scanned
  let p := x.relabel j
  let q := a.relabel j
  let t : Fin 2 → OTerm β := ![p,q]
  have accepted := renameInto held j Δ keep
  simp only [programRename,sucRelabel,zRelabel,binaryInputsRename] at accepted
  let zero := programGraph scratchMember z ![baseBag,q]
  let one := memberGraph baseBag q
  have branchCases : Nonempty (Derivation B Δ (zero ⊔ one)) :=
    exact_ScratchMemberBoolean B β Δ baseBag q
  apply stationaryCases branchCases
  · have rejected : Nonempty (Derivation B (zero :: Δ) zero) := hyp
    have missing := makeSlotMember ps p q baseBag z (wk scanned) rejected
    have fromExtra := zeroBranchElim base extra (literal 2 1) (suc z) t missing (wk accepted)
    apply recoverBag es p q (goal.relabel j) fromExtra
    intro γ k Ω bag stay read member
    have retain (f : Formula α) (hf : f ∈ Γ) : f.relabel (k ∘ j) ∈ Ω := by
      simpa only [formulaRelabelComposition] using stay (f.relabel j)
        (List.mem_cons_of_mem zero (keep f hf))
    rw [formulaRelabelComposition]
    simp only [p,q,Term.relabel_relabel] at read member
    exact use true γ (k ∘ j) Ω bag retain read member
  · have present : Nonempty (Derivation B (one :: Δ) one) := hyp
    exact use false β j (one :: Δ) baseBag
      (fun f hf => List.mem_cons_of_mem one (keep f hf)) (wk scanned) present

#print axioms exact_ConstructorArgumentCases

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesArgumentProofV2
