module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalDirectTypedScratchIntroProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFunctionalRawRepackProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof

/-! Open derivations for the frozen constructor bag readers, target SHA-256
6b0a77508536a228f73a9817b5abcd9b367993abd8d815cb9f87f86e9160cc36. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesBagsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch constantZero)
open ID1Completion.InternalAcceptanceBranchProof
  (zeroBranchElim successorBranchElim zeroBranchIntro successorBranchIntro)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalAcceptanceSupportProof (programCases programCompositionCases)
open ID1Completion.InternalControlGraphSupportProof
  (compositionValue projectionValue programRename valueUnique headTransport)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (sucNeZeroApply)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalDirectBoundaryGuardsTargets (typedScratch scalarFailures)
open NumberedWindowInternalDirectTypedScratchIntroProof (exact_TypedScratchNil)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeProof (optionGraphCases)
open NumberedWindowInternalFunctionalRawRepack (repack)
open NumberedWindowInternalFunctionalRawRepackProof (exact_FunctionalRawRepackParser)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePathEnvelope (applyUnary)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (inputsRename unaryRename makeUnary moveReport)
open NumberedWindowInternalSparseScratchMembership (scratchMember)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (baseOf extrasOf)

attribute [local irreducible] programGraph

variable {body : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem typedScratchUnit (scalar : Program 1) (o s : OTerm α)
    (h : Nonempty (Derivation body Γ (unary (typedScratch scalar) (suc o) s))) :
    Nonempty (Derivation body Γ (unary (typedScratch scalar) (suc z) s)) := by
  apply optionGraphCases (scalarFailures scalar) ![s] (unary (typedScratch scalar) (suc z) s)
  · intro β j Δ keep misses
    rw [inputsRename] at misses
    rw [unaryRename, sucRelabel, zRelabel]
    exact zeroBranchIntro (scalarFailures scalar) (constantOne 1) (constantZero 1) (suc z)
      ![s.relabel j] misses (literalGraph 1 ![s.relabel j])
  · intro β j Δ k keep hit
    rw [inputsRename] at hit
    rw [unaryRename, sucRelabel, zRelabel]
    have h' := moveReport j Δ keep (typedScratch scalar) (suc o) s h
    rw [sucRelabel] at h'
    have bad := successorBranchElim (scalarFailures scalar) (constantOne 1) (constantZero 1)
      (suc (o.relabel j)) k ![s.relabel j] hit h'
    obtain ⟨e⟩ := valueUnique (constantZero 1) (suc (o.relabel j)) z
      ![s.relabel j] bad (constantZeroValue ![s.relabel j])
    exact ⟨Derivation.explosion (sucNeZeroApply e)⟩

private theorem checkedScratchTyped (scalar candidate : Program 1) (x s : OTerm α)
    (h : Nonempty (Derivation body Γ (unary (checkedScratch scalar candidate) s x))) :
    Nonempty (Derivation body Γ (unary (typedScratch scalar) (suc z) s)) := by
  apply programCases candidate ![x]
  intro β j Δ v keep observed
  rw [inputsRename] at observed
  rw [unaryRename, sucRelabel, zRelabel]
  have held := moveReport j Δ keep (checkedScratch scalar candidate) s x h
  apply optionGraphCases (typedScratch scalar) ![v]
    (unary (typedScratch scalar) (suc z) (s.relabel j))
  · intro γ k Ω retain rejected
    rw [inputsRename] at rejected
    rw [unaryRename, sucRelabel, zRelabel]
    let q := (x.relabel j).relabel k
    let out := (s.relabel j).relabel k
    have seen := moveReport k Ω retain candidate v (x.relabel j) observed
    have test := makeUnary (typedScratch scalar) candidate z q (v.relabel k) rejected seen
    have held' := moveReport k Ω retain (checkedScratch scalar candidate) (s.relabel j) (x.relabel j) held
    have result := zeroBranchElim (applyUnary (typedScratch scalar) candidate) (constantZero 1)
      candidate out ![q] test held'
    exact headTransport (typedScratch scalar) (suc z) z out Fin.elim0
      (valueUnique (constantZero 1) z out ![q] (constantZeroValue ![q]) result)
      (exact_TypedScratchNil scalar body γ Ω)
  · intro γ k Ω u retain accepted
    rw [inputsRename] at accepted
    rw [unaryRename, sucRelabel, zRelabel]
    let q := (x.relabel j).relabel k
    let out := (s.relabel j).relabel k
    let cur := v.relabel k
    have seen := moveReport k Ω retain candidate v (x.relabel j) observed
    have test := makeUnary (typedScratch scalar) candidate (suc u) q cur accepted seen
    have held' := moveReport k Ω retain (checkedScratch scalar candidate) (s.relabel j) (x.relabel j) held
    have result := successorBranchElim (applyUnary (typedScratch scalar) candidate) (constantZero 1)
      candidate out u ![q] test held'
    exact headTransport (typedScratch scalar) (suc z) cur out Fin.elim0
      (valueUnique candidate cur out ![q] seen result)
      (typedScratchUnit scalar u cur accepted)

theorem exact_BagOutput : BagOutput := by
  intro scalar least types extras body α Γ x m goal held use
  let scratch := scratchBag scalar least types extras
  apply programCompositionCases repack (fun _ : Fin 1 => scratch) m ![x] goal held
  intro β j ys Δ keep packed inner
  have bag := inner 0
  change Nonempty (Derivation body Δ (programGraph scratch (ys 0)
    (fun i : Fin 1 => ((![x] : Fin 1 → OTerm α) i).relabel j))) at bag
  rw [inputsRename] at bag
  have tape : ys = ![ys 0] := by
    funext i
    obtain rfl := Fin.eq_zero i
    rfl
  rw [tape] at packed
  have fed := exact_FunctionalRawRepackParser (m.relabel j) (ys 0) packed
  exact use β j Δ (ys 0) keep bag fed
    (checkedScratchTyped scalar _ (x.relabel j) (ys 0) bag)

private theorem slotMemberOf (p : Program 1) (x scratch a : OTerm α)
    (read : Nonempty (Derivation body Γ (unary p scratch x)))
    (member : Nonempty (Derivation body Γ (memberGraph scratch a))) :
    Nonempty (Derivation body Γ (programGraph (slotMember p) (suc z) ![x, a])) := by
  let xSlot : Program 2 := .composition p (fun _ : Fin 1 => .projection 0)
  have first : Nonempty (Derivation body Γ (programGraph xSlot scratch ![x, a])) := by
    apply compositionValue p (fun _ => .projection 0) scratch ![x, a] ![x] read
    intro i
    obtain rfl := Fin.eq_zero i
    exact projectionValue 0 ![x, a]
  apply compositionValue scratchMember ![xSlot, .projection 1] (suc z) ![x, a] ![scratch, a] member
  intro i
  exact Fin.cases first (Fin.cases (projectionValue 1 ![x, a]) (fun k => Fin.elim0 k)) i

theorem exact_BagMemberArgument : BagMemberArgument := by
  intro scalar least types extras body α Γ x s a read member
  let b := slotMember (scratchBag scalar least types false)
  let e := slotMember (scratchBag scalar least types true)
  let tape : Fin 2 → OTerm α := ![x, a]
  cases extras
  · exact successorBranchIntro b e (literal 2 1) (suc z) z tape
      (slotMemberOf _ x s a read member) (literalGraph 1 tape)
  · have held : Nonempty (Derivation body Γ (programGraph e (suc z) tape)) :=
      slotMemberOf _ x s a read member
    apply optionGraphCases b tape
    · intro β j Δ keep rejected
      have held' := renameInto held j Δ keep
      simp only [tape, programRename, sucRelabel, zRelabel, binaryInputsRename] at held' rejected
      simp only [programRename, sucRelabel, zRelabel, binaryInputsRename]
      exact zeroBranchIntro b e (literal 2 1) (suc z) ![x.relabel j, a.relabel j]
        rejected held'
    · intro β j Δ k _ accepted
      simp only [tape, binaryInputsRename] at accepted
      simp only [programRename, sucRelabel, zRelabel, binaryInputsRename]
      exact successorBranchIntro b e (literal 2 1) (suc z) k ![x.relabel j, a.relabel j]
        accepted (literalGraph 1 ![x.relabel j, a.relabel j])

theorem exact_ConstructorBagTotalRows : ConstructorBagTotalRows := by
  intro S K W A P Q c
  constructor
  · intro α Γ x goal _ _ next
    apply programCases Q.base ![x] goal
    intro β j Δ m keep found
    apply next β j Δ m keep
    simpa only [baseOf, inputsRename] using found
  · intro α Γ x goal _ _ next
    apply programCases Q.extras ![x] goal
    intro β j Δ m keep found
    apply next β j Δ m keep
    simpa only [extrasOf, inputsRename] using found

#print axioms exact_BagOutput
#print axioms exact_BagMemberArgument
#print axioms exact_ConstructorBagTotalRows

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesBagsProofV1
