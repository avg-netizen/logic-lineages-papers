module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsArgumentTransferTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesArgumentProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesBagsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderReadProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorInductionSyntaxV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionProof

/-! Transplant argument computation using the actual accepted mark and
lower scratch-coordinate reports. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsArgumentTransferProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalAcceptanceSupportProof (programCases compositionRecover)
open ID1Completion.InternalAdditionLawsProof (impSubst)
open ID1Completion.InternalClosedProgramsBindingProof (actualFiniteUniversalIntroduction elimination)
open ID1Completion.InternalControlGraphSupportProof (programRename headTransport outputTransport valueUnique)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalEqualityTestProof (equalityOfAcceptance)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalRawListRecursionProof (nilRecover)
open ID1Completion.InternalRecursionClosureSyntaxProof (conjunctionSubst)
open ID1Completion.InternalRecursionGraphSyntaxProof (witnessLift)
open ID1Completion.InternalTagArithmeticSyntaxProof (emb suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (symm sucNeZeroApply)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowComputabilityFormulaTargets (formula)
open NumberedWindowInternalProbeTargets (typedAt)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (inputsRename moveReport)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseScratchMembership
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof (graphRename)
open Paper16AccessibilityMilestoneConstructorCoordinatesArgumentProofV2 (exact_ConstructorArgumentCases)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsProofV1 (exact_BagMemberArgument)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderReadProofV2 (atEndpointRecover compareRecover)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2
open Paper16AccessibilityMilestoneConstructorInductionSyntaxV2 (argumentOfSubst argumentsRename)
open Paper16AccessibilityMilestoneConstructorRuleRowsArgumentTransferTargetsV1
open Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelTargetsV2 (emptyScratchTest)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
  (conjunctionIntro conjunctionElim andI andL andR mp hyp impI typedSubst computableSubst)

attribute [local irreducible] programGraph

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem copyMember (i : Program 1) (L : Program 3) (types : List Nat) (extras : Bool)
    (y x a b : OTerm α)
    (same : Nonempty (Derivation B Γ
      (Accepted (compareValues equalityTest (scratchBag i L types extras)) y x)))
    (bag : Nonempty (Derivation B Γ (unary (scratchBag i L types extras) b y)))
    (member : Nonempty (Derivation B Γ (memberGraph b a))) :
    Nonempty (Derivation B Γ (programGraph (constructorArgument i L types) (suc z) ![x,a])) := by
  let p := scratchBag i L types extras
  apply programCases p ![x]
  intro β j Δ b₀ keep read
  rw [inputsRename] at read
  let y' := y.relabel j
  let x' := x.relabel j
  let b' := b.relabel j
  let a' := a.relabel j
  simp only [programRename,binaryInputsRename,sucRelabel,zRelabel]
  have rel := renameInto same j Δ keep
  simp only [Accepted,programRename,binaryInputsRename,sucRelabel,zRelabel] at rel
  have target := moveReport j Δ keep p b y bag
  have occ := renameInto member j Δ keep
  rw [graphRename] at occ
  have eq := equalityOfAcceptance b' b₀ (compareRecover equalityTest p y' x' b' b₀ rel target read)
  obtain ⟨eq⟩ := eq
  have source := outputTransport p b₀ b' ![x'] ⟨symm eq⟩ read
  exact exact_BagMemberArgument i L types extras B β Δ x' b' a' source occ

private theorem emptyMember (p : Program 1) (y x b a : OTerm α)
    (empty : Nonempty (Derivation B Γ (Accepted (atEndpoint (emptyScratchTest p) 0) y x)))
    (bag : Nonempty (Derivation B Γ (unary p b y)))
    (member : Nonempty (Derivation B Γ (memberGraph b a))) :
    Nonempty (Derivation B Γ (⊥ : Formula α)) := by
  have check := atEndpointRecover (emptyScratchTest p) 0 ![y,x] (suc z) empty
  have eqBit : Nonempty (Derivation B Γ (Accepted equalityTest b z)) := by
    apply compositionRecover equalityTest ![p,constantZero 1] (suc z) ![y] ![b,z] check
    intro j
    exact Fin.cases bag (Fin.cases (constantZeroValue ![y]) (fun k => Fin.elim0 k)) j
  have eq := equalityOfAcceptance b z eqBit
  have nil : Nonempty (Derivation B Γ (memberGraph z a)) :=
    headTransport scratchMember (suc z) b z ![a] eq member
  have invalid := nilRecover memberBase memberStep (suc z) ![a] nil
  obtain ⟨bad⟩ := valueUnique memberBase (suc z) z ![a] invalid (constantZeroValue ![a])
  exact ⟨sucNeZeroApply bad⟩

theorem exact_ScratchArgumentTransfer : ExactScratchArgumentTransfer := by
  intro i L types B α Γ y x a base extra held
  apply exact_ConstructorArgumentCases i L types B α Γ y a
    (programGraph (constructorArgument i L types) (suc z) ![x,a]) held
  intro extras β j Δ b keep bag member
  simp only [programRename,binaryInputsRename,sucRelabel,zRelabel]
  cases extras
  · have base' := renameInto base j Δ keep
    simp only [Accepted,programRename,binaryInputsRename,sucRelabel,zRelabel] at base'
    exact copyMember i L types false (y.relabel j) (x.relabel j) (a.relabel j) b base' bag member
  · rcases extra with equal | empty
    · have same := renameInto equal j Δ keep
      simp only [Accepted,programRename,binaryInputsRename,sucRelabel,zRelabel] at same
      exact copyMember i L types true (y.relabel j) (x.relabel j) (a.relabel j) b same bag member
    · have zero := renameInto empty j Δ keep
      simp only [Accepted,programRename,binaryInputsRename,sucRelabel,zRelabel] at zero
      obtain ⟨bad⟩ := emptyMember (scratchBag i L types true) (y.relabel j)
        (x.relabel j) b (a.relabel j) zero bag member
      exact ⟨Derivation.explosion bad⟩

private theorem argumentAt (p : Program 3) (h : Program 2) (P : StackPrograms)
    (τ : LogicLineages.OrdinalComparison.Source.Ty) (x a : OTerm α)
    (held : Nonempty (Derivation B Γ (argumentsAt p h P τ x)))
    (member : Nonempty (Derivation B Γ (argumentOf P x a)))
    (typed : Nonempty (Derivation B Γ (typedAt h τ a))) :
    Nonempty (Derivation B Γ (formula p τ a)) := by
  have row := elimination B α 1 Γ (argumentsMatrix p h P τ x) (fun i => emb (![a] i)) held
  have eq : (Sum.elim FirstOrder.Language.Term.var (fun i => emb (![a] i)) :
      α ⊕ Fin 1 → ID1Completion.InternalCalculus.Term α) =
      (fun k => emb (Sum.elim FirstOrder.Language.Term.var ![a] k)) := by
    funext k
    cases k <;> rfl
  rw [eq] at row
  simp only [argumentsMatrix,impSubst,conjunctionSubst,argumentOfSubst,typedSubst,
    computableSubst,witnessLift,FirstOrder.Language.Term.subst,Sum.elim_inr] at row
  exact mp row (andI member typed)

theorem exact_ArgumentComputabilityTransfer : ExactArgumentComputabilityTransfer := by
  intro p h P types B α Γ y x source move
  apply conjunctionIntro
  intro f listed
  obtain ⟨τ,found,rfl⟩ := List.mem_map.mp listed
  apply actualFiniteUniversalIntroduction B α 1 Γ (argumentsMatrix p h P τ y)
  let j : α → α ⊕ Fin 1 := Sum.inl
  let a : OTerm (α ⊕ Fin 1) := .var (.inr 0)
  let premise := argumentOf P (y.relabel j) a ⊓ typedAt h τ a
  let Δ := premise :: Γ.map (fun f => f.relabel j)
  have keep (f : Formula α) (hf : f ∈ Γ) : f.relabel j ∈ Δ :=
    List.mem_cons_of_mem premise (List.mem_map.mpr ⟨f,hf,rfl⟩)
  have evidence : Nonempty (Derivation B Δ premise) := hyp
  have arguments := renameInto source j Δ keep
  rw [argumentsRename] at arguments
  have row : Nonempty (Derivation B Δ (argumentsAt p h P τ (x.relabel j))) :=
    conjunctionElim _ arguments _ (List.mem_map.mpr ⟨τ,found,rfl⟩)
  exact impI (argumentAt p h P τ (x.relabel j) a row (move _ j Δ a keep (andL evidence)) (andR evidence))

#print axioms exact_ScratchArgumentTransfer
#print axioms exact_ArgumentComputabilityTransfer

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsArgumentTransferProofV1
